#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
lake build Cjr.Cangjie.Emit Cjr.LinkedList.Heap Cjr.Concurrent.Properties
out="$PWD/.lake/webview-proof"
mkdir -p "$out"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
cd Applications/webview
for module in Webview Controls; do
    lean -o "$out/$module.olean" "$module.lean"
done
lean --run Controls.lean "$out/controls.cj"
cmp controls.cj "$out/controls.cj"
cd Proof
for module in Host HostPrefix Replay Caption Separation Linked Shell ShellMachine HostClean RaceFreedom Lifetime Framing Ownership OwnershipSteps OwnershipTrace ControlsProof HostRuns LinkedRuns EventDelivery WorkerShutdown ViewProtocol StatusOrder ProtocolABI ControlsConcurrency; do
    lean -o "$out/$module.olean" "$module.lean"
done
lean CheckProof.lean
