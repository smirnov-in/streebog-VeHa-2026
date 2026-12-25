ROCQ ?= rocq

.PHONY: all starter check

all: starter

starter:
	$(ROCQ) compile Streebog.v
	$(ROCQ) compile Task.v

check: starter
	$(ROCQ) compile Spec.v
	$(ROCQ) compile Padding.v
	$(ROCQ) compile TestHash.v
	$(ROCQ) compile Boundary.v
	$(if $(wildcard Test.v),$(ROCQ) compile Test.v)
