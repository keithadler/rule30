#!/bin/bash
# hard stop: after $1 seconds delete every pod this project created (names r30-*); never touches other projects' pods
cd ~/rule30/cloud; sleep "$1"; python3 rp.py killall >> watchdog.log 2>&1; date >> watchdog.log
