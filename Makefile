all: check-soundness check-invalid

check-soundness:
	cbmc main.c --function check_soundness --trace

check-invalid:
	cbmc main.c --function check_invalid_preserved --trace

.PHONY: all check-soundness check-invalid
