ROCQ ?= rocq

.PHONY: all main extract

all: main

Streebog.vo: Streebog.v
	$(ROCQ) compile Streebog.v

Task.vo: Task.v
	$(ROCQ) compile Task.v

main: Streebog.vo Task.vo

extract: main
	$(ROCQ) compile Extract.v
