# Coq 证明的本地验证入口
COQC ?= coqc

.PHONY: all verify clean

all: verify

verify:
	COQC="$(COQC)" bash ./verify.sh

clean:
	rm -f FifoProof.vo FifoProof.glob FifoProof.aux

# 也可直接：coqc FifoProof.v
