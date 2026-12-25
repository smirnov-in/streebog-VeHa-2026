ROCQ ?= rocq

.PHONY: all starter check

all: starter

starter:
	$(ROCQ) compile Streebog.v
	$(ROCQ) compile Task.v

check: starter
	$(ROCQ) compile Test.v
