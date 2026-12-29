.PHONY: check lean manifest audit
check: manifest lean
manifest:
	sha256sum -c SHA256SUMS
lean:
	cd lean && lake build
	python3 verification/audit.py
audit:
	python3 verification/audit.py --recorded
