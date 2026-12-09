# OPT-03: measure one verification stage (wall time, CPU time, peak memory) on Windows.
# The command runs in bash inside a Windows Job object, so the CPU time and the peak
# memory include every child process (lake, lean, git ...). Peak memory is the job's peak
# committed memory (PeakJobMemoryUsed) and the largest single process (PeakProcessMemoryUsed).
#
# Usage: powershell -NoProfile -File measure.ps1 -Name <stage> -Command "<bash command>" -Out <tsv>
# Appends: stage, exit, wall_s, cpu_user_s, cpu_kernel_s, peak_job_MiB, peak_process_MiB
param([string]$Name, [string]$Command, [string]$Out, [string]$Bash = "C:\Program Files\Git\bin\bash.exe")
$ErrorActionPreference = "Stop"
Add-Type -TypeDefinition @"
using System;
using System.Runtime.InteropServices;
public static class FtJob {
  [StructLayout(LayoutKind.Sequential)] public struct IO_COUNTERS { public ulong a,b,c,d,e,f; }
  [StructLayout(LayoutKind.Sequential)] public struct BASIC_LIMIT {
    public long PerProcessUserTimeLimit, PerJobUserTimeLimit; public uint LimitFlags;
    public UIntPtr MinimumWorkingSetSize, MaximumWorkingSetSize; public uint ActiveProcessLimit;
    public UIntPtr Affinity; public uint PriorityClass, SchedulingClass; }
  [StructLayout(LayoutKind.Sequential)] public struct EXT_LIMIT {
    public BASIC_LIMIT Basic; public IO_COUNTERS Io; public UIntPtr ProcessMemoryLimit, JobMemoryLimit,
    PeakProcessMemoryUsed, PeakJobMemoryUsed; }
  [StructLayout(LayoutKind.Sequential)] public struct BASIC_ACCT {
    public long TotalUserTime, TotalKernelTime, ThisPeriodTotalUserTime, ThisPeriodTotalKernelTime;
    public uint TotalPageFaultCount, TotalProcesses, ActiveProcesses, TotalTerminatedProcesses; }
  [DllImport("kernel32.dll", SetLastError=true)] public static extern IntPtr CreateJobObject(IntPtr a, string n);
  [DllImport("kernel32.dll", SetLastError=true)] public static extern bool AssignProcessToJobObject(IntPtr j, IntPtr p);
  [DllImport("kernel32.dll", SetLastError=true)] public static extern bool QueryInformationJobObject(IntPtr j, int c, out EXT_LIMIT i, int l, IntPtr r);
  [DllImport("kernel32.dll", SetLastError=true)] public static extern bool QueryInformationJobObject(IntPtr j, int c, out BASIC_ACCT i, int l, IntPtr r);
}
"@
$job = [FtJob]::CreateJobObject([IntPtr]::Zero, $null)
$psi = New-Object System.Diagnostics.ProcessStartInfo
$psi.FileName = $Bash
$psi.Arguments = "-c `"$($Command -replace '"','\"')`""
$psi.UseShellExecute = $false
$sw = [Diagnostics.Stopwatch]::StartNew()
$p = [Diagnostics.Process]::Start($psi)
[void][FtJob]::AssignProcessToJobObject($job, $p.Handle)
$p.WaitForExit()
$sw.Stop()
$acct = New-Object FtJob+BASIC_ACCT; $ext = New-Object FtJob+EXT_LIMIT
[void][FtJob]::QueryInformationJobObject($job, 1, [ref]$acct, [Runtime.InteropServices.Marshal]::SizeOf($acct), [IntPtr]::Zero)
[void][FtJob]::QueryInformationJobObject($job, 9, [ref]$ext, [Runtime.InteropServices.Marshal]::SizeOf($ext), [IntPtr]::Zero)
$row = "{0}`t{1}`t{2:F1}`t{3:F1}`t{4:F1}`t{5:F0}`t{6:F0}" -f $Name, $p.ExitCode, $sw.Elapsed.TotalSeconds,
  ($acct.TotalUserTime / 1e7), ($acct.TotalKernelTime / 1e7),
  ([double]$ext.PeakJobMemoryUsed.ToUInt64() / 1MB), ([double]$ext.PeakProcessMemoryUsed.ToUInt64() / 1MB)
Add-Content -Path $Out -Value $row -Encoding utf8
Write-Output $row
