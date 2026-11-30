import Bank.Bytecode

/-! Closed decoding certificates. Each equality executes from PC zero. Every
branch ends in a normal return or a revert, so the evaluation fuel suffices. -/
namespace Bank.Paths
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def slot : W := .hash .caller 1
def mask : W := .num (BitVec.ofNat 256 (2^160-1))
def locked : Writes := [(3,1)]
def beforeCall (t : Tree) := Tree.branch .value (.branch (.load 3) t .revert) .revert
def checked (a b : W) (k : Tree) := Tree.branch (.bin .gt a b) k .revert

def transferFrom : Message :=
  ⟨.bin .band mask (.load 0), 0, 100, 0x23b872dd, [.caller,.self,.arg]⟩

def deposit : Tree :=
  let bal := readStore slot locked
  let credited := W.bin .add bal .arg
  let ws := (slot,credited)::locked
  let total := readStore 2 ws
  let increased := W.bin .add total .arg
  beforeCall (.call transferFrom
    (checked bal credited (checked total increased
      (.ok ((3,0)::(2,increased)::ws) [transferFrom] 0 []))) .revert .revert)

def withdraw : Tree :=
  let bal := readStore slot locked
  let debited := W.bin .sub bal .arg
  let ws := (slot,debited)::locked
  let total := readStore 2 ws
  let decreased := W.bin .sub total .arg
  let ws := (2,decreased)::ws
  let transfer : Message := ⟨.bin .band mask (readStore 0 ws), 0, 68, 0xa9059cbb, [.caller,.arg]⟩
  beforeCall (checked .arg bal (checked debited bal (checked decreased total
    (.call transfer (.ok ((3,0)::ws) [transfer] 0 []) .revert .revert))))

theorem deposit_paths : execute runtime (abi runtime 0xb6b55f25 true) = deposit := by decide +kernel
theorem withdraw_paths : execute runtime (abi runtime 0x2e1a7d4d true) = withdraw := by decide +kernel

def getter (v : W) := Tree.branch .value (.ok [] [] 32 [v]) .revert

theorem total_paths : execute runtime (abi runtime 0x7d882097 false) = getter (.load 2) := by decide +kernel
theorem token_paths : execute runtime (abi runtime 0xfc0c546a false) =
    getter (.bin .band (.load 0) mask) := by decide +kernel
theorem balance_paths : execute runtime (abi runtime 0x27e235e3 true) =
    let addr := W.bin .band .arg mask
    .branch .value (.branch (.bin .sub .arg addr) (.ok [] [] 32 [.load (.hash addr 1)]) .revert) .revert :=
  by decide +kernel

def runtimeWords : List W :=
  (List.range ((runtime.size+31)/32)).map fun j =>
    .num (BitVec.ofNat 256 (runtime.read (32*j) (min 32 (runtime.size-32*j))))

def constructor : Tree :=
  let addr := W.bin .band .arg mask
  let high := W.num (~~~(BitVec.ofNat 256 (2^160-1)))
  .branch .value (.branch (.bin .sub .arg addr)
    (.ok [(0,.bin .bor (.bin .band high (.load 0)) addr)] [] runtime.size runtimeWords) .revert) .revert

theorem constructor_paths : execute creation (deployContext creation) = constructor := by decide +kernel

end Bank.Paths
