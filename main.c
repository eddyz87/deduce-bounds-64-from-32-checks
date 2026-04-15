#include <stdint.h>
#include <stdbool.h>
#include <limits.h>

typedef uint64_t u64;
typedef int64_t  s64;
typedef uint32_t u32;
typedef int32_t  s32;

#define U32_MAX		((u32)~0U)
#define S32_MIN		((s32)INT_MIN)
#define S32_MAX		((s32)INT_MAX)
#define BIT_ULL(nr)	(1ULL << (nr))

struct bpf_reg_state {
	s64 smin_value;
	s64 smax_value;
	u64 umin_value;
	u64 umax_value;
	s32 s32_min_value;
	s32 s32_max_value;
	u32 u32_min_value;
	u32 u32_max_value;
};

/* CBMC nondet primitives */
u64 nondet_u64(void);
s64 nondet_s64(void);
u32 nondet_u32(void);
s32 nondet_s32(void);

static u64 u64_tighten_umin(u64 lo, u64 hi, u32 b_min, u32 b_max)
{
	u32 b_len = b_max - b_min;
	u64 a_len = hi - lo;
	u64 cand;

	/* lo32(lo) already in [b_min, b_max]? */
	if ((u32)((u32)lo - b_min) <= b_len)
		return lo;
	/* Set lo32 to b_min and check if it's in the range [lo, hi] */
	cand = (lo & ~(u64)U32_MAX) | b_min;
	if (cand - lo <= a_len)
		return cand;
	/* Advance to the next 2^32 block */
	return cand + BIT_ULL(32);
}

/*
 * Find the largest v <= hi such that (u32)v is in the circular u32 range
 * [b_min, b_max].
 */
static u64 u64_tighten_umax(u64 lo, u64 hi, u32 b_min, u32 b_max)
{
	u32 b_len = b_max - b_min;
	u64 a_len = hi - lo;
	u64 cand;

	/* lo32(hi) already in [b_min, b_max]? */
	if ((u32)((u32)hi - b_min) <= b_len)
		return hi;
	/* Set lo32 to b_max and check if it's in the range [lo, hi] */
	cand = (hi & ~(u64)U32_MAX) | b_max;
	if (hi - cand <= a_len)
		return cand;
	/* Retreat to the previous 2^32 block */
	return cand - BIT_ULL(32);
}

static void deduce_bounds_64_from_32(struct bpf_reg_state *reg)
{
	/* Try to tighten 64-bit bounds from 32-bit knowledge, using 32-bit
	 * values on both sides of 64-bit range in hope to have tighter range.
	 * E.g., if r1 is [0x1'00000000, 0x3'80000000], and we learn from
	 * 32-bit signed > 0 operation that s32 bounds are now [1; 0x7fffffff].
	 * With this, we can substitute 1 as low 32-bits of _low_ 64-bit bound
	 * (0x100000000 -> 0x100000001) and 0x7fffffff as low 32-bits of
	 * _high_ 64-bit bound (0x380000000 -> 0x37fffffff) and arrive at a
	 * better overall bounds for r1 as [0x1'000000001; 0x3'7fffffff].
	 * We just need to make sure that derived bounds we are intersecting
	 * with are well-formed ranges in respective s64 or u64 domain, just
	 * like we do with similar kinds of 32-to-64 or 64-to-32 adjustments.
	 */
	u32 b_min, b_max;

	/*
	 * If [u32_min_value, u32_max_value] is conservative, i.e. [0, U32_MAX],
	 * use [s32_min_value, s32_max_value] for tightening.
	 */
	if (reg->u32_min_value == 0 && reg->u32_max_value == U32_MAX) {
		b_min = (u32)reg->s32_min_value;
		b_max = (u32)reg->s32_max_value;
	} else {
		b_min = reg->u32_min_value;
		b_max = reg->u32_max_value;
	}

	reg->umin_value = u64_tighten_umin(reg->umin_value, reg->umax_value, b_min, b_max);
	reg->umax_value = u64_tighten_umax(reg->umin_value, reg->umax_value, b_min, b_max);

	/* u32 -> s64 tightening uses the same circular algorithm. */
	reg->smin_value = (s64)u64_tighten_umin((u64)reg->smin_value, (u64)reg->smax_value,
						reg->u32_min_value, reg->u32_max_value);
	reg->smax_value = (s64)u64_tighten_umax((u64)reg->smin_value, (u64)reg->smax_value,
						reg->u32_min_value, reg->u32_max_value);

}

static struct bpf_reg_state mk_reg(void)
{
	return (struct bpf_reg_state) {
		.umin_value    = nondet_u64(),
		.umax_value    = nondet_u64(),
		.smin_value    = nondet_s64(),
		.smax_value    = nondet_s64(),
		.u32_min_value = nondet_u32(),
		.u32_max_value = nondet_u32(),
		.s32_min_value = nondet_s32(),
		.s32_max_value = nondet_s32(),
	};
}

// __CPROVER_forall does not allow function call in quantifiers
#define in_all(v, reg)							\
	(((reg)->umin_value    <= (u64)(v) && (u64)(v) <= (reg)->umax_value) &&	\
	 ((reg)->smin_value    <= (s64)(v) && (s64)(v) <= (reg)->smax_value) &&	\
	 ((reg)->u32_min_value <= (u32)(v) && (u32)(v) <= (reg)->u32_max_value) && \
	 ((reg)->s32_min_value <= (s32)(v) && (s32)(v) <= (reg)->s32_max_value))

static void check_soundness(void)
{
	struct bpf_reg_state reg = mk_reg();
	u64 v = nondet_u64();

	__CPROVER_assume(in_all(v, &reg));
	deduce_bounds_64_from_32(&reg);
	__CPROVER_assert(in_all(v, &reg), "soundness: valid value must remain in tightened state");
}

static void check_invalid_preserved(void)
{
	struct bpf_reg_state reg = mk_reg();

	/* Pre: state is invalid — no value satisfies all bounds */
	__CPROVER_assume(__CPROVER_forall { u64 w; !in_all(w, &reg) });
	deduce_bounds_64_from_32(&reg);
	/* Post: state must still be invalid */
	u64 v = nondet_u64();
	__CPROVER_assert(!in_all(v, &reg), "invalid state in_allnvalid after tightening");
}

void main(void)
{
	check_soundness();
	check_invalid_preserved();
}
