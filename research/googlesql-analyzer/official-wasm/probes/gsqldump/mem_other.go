//go:build !windows

package main

func peakWorkingSetMB() int { return -1 }
