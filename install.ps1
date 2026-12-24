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
Uninstalling removes only what this script or `flowtract setup` made, and names what it leaves: a version directory
with VERSION and bin\flowtract.exe, a directory with the mark of either, the junction `current` to a version.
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

# what is recognised as ours; a link never is, except `current`
$form = '^[0-9]+\.[0-9]+\.[0-9]+(-dev\.[0-9]+)?$'
function Test-Own($item) { -not $item.LinkType -and $item.PSIsContainer }
function Test-File([string]$path) { Test-Path -LiteralPath $path -PathType Leaf }
function Test-Version($item) { (Test-Own $item) -and $item.Name -match $form -and (Test-File (Join-Path $item.FullName "VERSION")) -and (Test-File (Join-Path $item.FullName "bin\flowtract.exe")) }
function Test-Marked($item) { (Test-Own $item) -and ((Test-File (Join-Path $item.FullName ".made-by-flowtract-setup")) -or (Test-File (Join-Path $item.FullName ".made-by-flowtract-install"))) }
function Get-Entries([string]$path) { if (Test-Path -LiteralPath $path) { @(Get-ChildItem -LiteralPath $path -Force) } }
function Remove-IfEmpty([string]$path) { if ((Test-Path -LiteralPath $path) -and -not (Get-ChildItem -LiteralPath $path -Force)) { Remove-Item -LiteralPath $path } }
function Remove-IfOurs($item, [bool]$ours) {
  if ($ours) {
    # the mark goes last, so that what an interrupted run leaves is still recognised
    if ($item.PSIsContainer) { Get-ChildItem -LiteralPath $item.FullName -Force | Where-Object { $_.Name -notlike ".made-by-flowtract-*" } | Remove-Item -Recurse -Force }
    Remove-Item -LiteralPath $item.FullName -Recurse -Force; "removed: $($item.FullName)"
  } else { "left: $($item.FullName) (not made by this script or flowtract setup)" }
}

$named = $Version -ne ""
if (-not $named) { $Version = $release }
$Version = $Version -replace '^v', ''
if ($Version -ne "" -and $Version -notmatch $form) { Stop-Install "not a version: $Version" }

$base = $env:FLOWTRACT_HOME
if (-not $base) { $base = Join-Path $env:USERPROFILE ".local\share\flowtract" }
if ($base -notmatch '^([A-Za-z]:[\\/]|\\\\).') { Stop-Install "FLOWTRACT_HOME is not an absolute path: $base" }
$versions = Join-Path $base "versions"
$current = Join-Path $base "current"
$used = ""
if (Test-Path -LiteralPath $current) {
  $link = Get-Item -LiteralPath $current -Force
  if ($link.LinkType -eq "Junction") {
    $target = @($link.Target)[0]
    if ((Split-Path -Leaf (Split-Path -Parent $target)) -eq "versions" -and (Split-Path -Leaf $target) -match $form) { $used = Split-Path -Leaf $target }
  }
  if (-not $used -and -not $Uninstall) { Stop-Install "$current is there and is not the junction this script makes; nothing was changed" }
}

if ($Uninstall) {
  if ($named) {
    if ($All) { Stop-Install "-All removes everything; leave -Version out" }
    if ($used -eq $Version) { Stop-Install "version $Version is the one in use; change to another one first, or leave -Version out to remove all" }
    $one = Join-Path $versions $Version
    if (-not (Test-Path -LiteralPath $one)) { Stop-Install "version $Version is not installed in $versions" }
    if (-not (Test-Version (Get-Item -LiteralPath $one -Force))) { Stop-Install "$one is not a version this script installed; nothing was removed" }
    Remove-Item -LiteralPath $one -Recurse -Force
    "removed: $one"
    exit 0
  }
  if ($used) { Remove-Current; "removed: $current" }
  elseif (Test-Path -LiteralPath $current) { "left: $current (not made by this script)" }
  foreach ($item in Get-Entries $versions) { Remove-IfOurs $item ((Test-Version $item) -or ($item.Name -like ".flowtract-new-*" -and (Test-Marked $item))) }
  Remove-IfEmpty $versions
  $toolchains = Join-Path $base "toolchains"
  if ($All) {
    foreach ($item in Get-Entries $toolchains) { Remove-IfOurs $item (Test-Marked $item) }
    Remove-IfEmpty $toolchains
    foreach ($item in Get-Entries $base) {
      if ($item.Name -eq "flowtract-setup-work") { Remove-IfOurs $item (Test-Marked $item) }
      if ($item.Name -eq "flowtract-setup.lock") { Remove-IfOurs $item (-not $item.LinkType -and -not $item.PSIsContainer -and $item.Length -eq 0) }
    }
  } elseif (Test-Path -LiteralPath $toolchains) {
    "left: $toolchains, the Lean toolchain of flowtract setup (-Uninstall -All removes it too)"
  }
  Remove-IfEmpty $base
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
  # what a run that was killed left here more than a day ago (a younger one may belong to a run going on now)
  foreach ($item in Get-Entries $versions) {
    if ($item.Name -like ".flowtract-new-*" -and (Test-Marked $item) -and $item.LastWriteTime -lt (Get-Date).AddDays(-1)) { Remove-Item -LiteralPath $item.FullName -Recurse -Force }
  }
  $work = Join-Path $versions (".flowtract-new-" + [Guid]::NewGuid().ToString("N").Substring(0, 6))
  New-Item -ItemType Directory -Force $work | Out-Null
  New-Item -ItemType File (Join-Path $work ".made-by-flowtract-install") | Out-Null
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
    # another run may have put it there meanwhile: then this fails and that one is used
    try { [IO.Directory]::Move((Join-Path $work $top), $place) } catch { if (-not (Test-Path -LiteralPath $place)) { throw } }
    if (-not (Test-Version (Get-Item -LiteralPath $place -Force))) { throw "$place is not complete; look at it, remove it and try again" }
  } catch {
    Stop-Install "$_"
  } finally {
    Remove-Item -LiteralPath $work -Recurse -Force -ErrorAction SilentlyContinue
  }
}

if ($used -ne $Version) {
  if ($used) { Remove-Current }
  try { New-Item -ItemType Junction -Path $current -Target $place | Out-Null } catch {
    $why = "$_"
    # is it there now, another run made it; otherwise the version that was in use is put back
    if (-not (Test-Path -LiteralPath $current)) {
      if ($used) { New-Item -ItemType Junction -Path $current -Target (Join-Path $versions $used) | Out-Null }
      Stop-Install "$current could not be made: $why$(if ($used) { "; version $used is in use as before" })"
    }
  }
}
& "$current\bin\flowtract.exe" --version
""
if ($used -and $used -ne $Version) { "Before, $used was in use. It stays; to remove it: install.ps1 -Uninstall -Version $used" }
"Installed in $place. Nothing else was changed. For this session:"
"  `$env:Path = `"$current\bin;`$env:Path`""
if ($env:FLOWTRACT_HOME) { "FLOWTRACT_HOME names $base`: set it in later sessions too, otherwise flowtract does not find the toolchain there." }
"To keep it, add $current\bin to the search path of your account (`"Edit environment variables for your account`")."
"Then, once: flowtract setup"
