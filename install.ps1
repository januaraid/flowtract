<#
Installs a development build of Flowtract for the current user, on Windows x86_64.

  powershell -ExecutionPolicy Bypass -File install.ps1 [-Version <v>] [-From <directory>]   install this version, or change to it
  powershell -ExecutionPolicy Bypass -File install.ps1 -Uninstall [-Version <v>] [-All]     remove Flowtract, or one version of it

-Version    0.1.0-dev.5, or v0.1.0-dev.5. The script of a release installs that release if this is left out.
-From       take the archive and its file .sha256 from this directory instead of fetching them.
-All        with -Uninstall: also the Lean toolchain that `flowtract setup` put beside Flowtract.

It fetches the archive and its .sha256 from the release page with the curl.exe of Windows, compares them, and
unpacks with the tar.exe of Windows. It writes below one directory only: %FLOWTRACT_HOME%, otherwise
%USERPROFILE%\.local\share\flowtract
  versions\<v>\   one directory per version; earlier versions stay until they are removed
  current         a junction to the version in use
It needs no administrator rights and does not change the search path: it prints the line to use. A version that
is there is not fetched again. A failure leaves the version in use as it was.
#>
param([string]$Version = "", [string]$From = "", [switch]$Uninstall, [switch]$All)
$ErrorActionPreference = "Stop"

$release = ""   # the version of the release this script was published with (scripts/release_check.py writes it)
$repository = "https://github.com/januaraid/flowtract"

function Stop-Install([string]$why) { [Console]::Error.WriteLine("install.ps1: $why"); exit 1 }
# deletes the junction itself, never what it points to
function Remove-Current { if (Test-Path -LiteralPath $current) { [IO.Directory]::Delete($current, $false) } }

$named = $Version -ne ""
if (-not $named) { $Version = $release }
$Version = $Version -replace '^v', ''
if ($Version -ne "" -and $Version -notmatch '^[0-9]+\.[0-9]+\.[0-9]+(-dev\.[0-9]+)?$') { Stop-Install "not a version: $Version" }

$base = $env:FLOWTRACT_HOME
if (-not $base) { $base = Join-Path $env:USERPROFILE ".local\share\flowtract" }
if ($base -notmatch '^([A-Za-z]:[\\/]|\\\\).') { Stop-Install "FLOWTRACT_HOME is not an absolute path: $base" }
$versions = Join-Path $base "versions"
$current = Join-Path $base "current"
$used = ""
if (Test-Path -LiteralPath $current) {
  $link = Get-Item -LiteralPath $current -Force
  if ($link.LinkType -ne "Junction") { Stop-Install "$current is there and is not the junction this script makes; nothing was changed" }
  $used = Split-Path -Leaf (@($link.Target)[0])
}

if ($Uninstall) {
  if ($named) {
    if ($All) { Stop-Install "-All removes everything; leave -Version out" }
    if ($used -eq $Version) { Stop-Install "version $Version is the one in use; change to another one first, or leave -Version out to remove all" }
    $one = Join-Path $versions $Version
    if (-not (Test-Path -LiteralPath $one)) { Stop-Install "version $Version is not installed in $versions" }
    Remove-Item -LiteralPath $one -Recurse -Force
    "removed: $one"
    exit 0
  }
  Remove-Current
  if (Test-Path -LiteralPath $versions) { Remove-Item -LiteralPath $versions -Recurse -Force }
  "removed: $versions and $current"
  $toolchains = Join-Path $base "toolchains"
  if ($All) {
    foreach ($name in "toolchains", "setup", "setup.lock") {
      $path = Join-Path $base $name
      if (Test-Path -LiteralPath $path) { Remove-Item -LiteralPath $path -Recurse -Force; "removed: $path" }
    }
  } elseif (Test-Path -LiteralPath $toolchains) {
    "left: $toolchains, the Lean toolchain of flowtract setup (-Uninstall -All removes it too)"
  }
  if ((Test-Path -LiteralPath $base) -and -not (Get-ChildItem -LiteralPath $base -Force)) { Remove-Item -LiteralPath $base }
  "If you added $current\bin to the search path of your account, take it out."
  exit 0
}
if ($All) { Stop-Install "-All belongs to -Uninstall" }
if (-not $Version) { Stop-Install "name the version: -Version <v> (the versions: $repository/releases)" }
if ($env:PROCESSOR_ARCHITECTURE -ne "AMD64" -and $env:PROCESSOR_ARCHITEW6432 -ne "AMD64") { Stop-Install "there is no build for Windows on $env:PROCESSOR_ARCHITECTURE; there is one for x86_64" }

$top = "flowtract-$Version-windows-x86_64"
$archive = "$top.zip"
$place = Join-Path $versions $Version
if (Test-Path -LiteralPath (Join-Path $place "bin\flowtract.exe")) {
  "version $Version is there already; nothing is fetched"
} else {
  if (Test-Path -LiteralPath $place) { Stop-Install "$place is there and is not complete; look at it, remove it and try again" }
  $work = Join-Path $versions (".new-" + [Guid]::NewGuid().ToString("N").Substring(0, 6))
  New-Item -ItemType Directory -Force $work | Out-Null
  try {
    foreach ($file in "$archive.sha256", $archive) {
      $to = Join-Path $work $file
      if ($From) {
        $source = Join-Path $From $file
        if (-not (Test-Path -LiteralPath $source)) { throw "$From has no $file" }
        Copy-Item -LiteralPath $source $to
      } else {
        "fetching $repository/releases/download/v$Version/$file"
        & "$env:SystemRoot\System32\curl.exe" --proto "=https" --tlsv1.2 -fSL --retry 3 --progress-bar -o $to "$repository/releases/download/v$Version/$file"
        if ($LASTEXITCODE -ne 0) { throw "$file could not be fetched. Is there a release v$Version ($repository/releases)? Nothing was installed" }
      }
    }
    $stated = ((Get-Content -LiteralPath (Join-Path $work "$archive.sha256") -TotalCount 1) -split '\s+')[0].ToLower()
    $got = (Get-FileHash -LiteralPath (Join-Path $work $archive) -Algorithm SHA256).Hash.ToLower()
    if ($stated.Length -ne 64 -or $got -ne $stated) { throw "the SHA-256 of $archive is $got, published is $stated. Nothing was installed; fetch it again, and do not use the file if it differs once more" }
    "SHA-256 as published: $got"
    & "$env:SystemRoot\System32\tar.exe" -xf (Join-Path $work $archive) -C $work
    if ($LASTEXITCODE -ne 0) { throw "$archive could not be unpacked; is there room for about 1 GB in $base?" }
    $program = Join-Path $work "$top\bin\flowtract.exe"
    if (-not (Test-Path -LiteralPath $program)) { throw "$archive does not contain $top\bin\flowtract.exe" }
    # before it is put in its place: does this system start it?
    & $program --version | Out-Null
    if ($LASTEXITCODE -ne 0) { throw "this system does not start the program; nothing was installed" }
    Move-Item -LiteralPath (Join-Path $work $top) $place
  } catch {
    Stop-Install "$_"
  } finally {
    Remove-Item -LiteralPath $work -Recurse -Force -ErrorAction SilentlyContinue
  }
}

Remove-Current
New-Item -ItemType Junction -Path $current -Target $place | Out-Null
& "$current\bin\flowtract.exe" --version
""
if ($used -and $used -ne $Version) { "Before, $used was in use. It stays; to remove it: install.ps1 -Uninstall -Version $used" }
"Installed in $place. Nothing else was changed. For this session:"
"  `$env:Path = `"$current\bin;`$env:Path`""
"To keep it, add $current\bin to the search path of your account (`"Edit environment variables for your account`")."
"Then, once: flowtract setup"
