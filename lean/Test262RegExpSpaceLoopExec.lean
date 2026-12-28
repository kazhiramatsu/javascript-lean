import Test262RegExpSpace

/-! Run the dynamic intrinsic on one live RegExp. The first
invocation either misses or creates a one-element match array. In
the latter case, a second invocation fails at the terminal position.
The receiver's lastIndex ends at positive zero in both cases. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpSpaceLoop
open Objects
open Values (Text Number)
open StringScripts (World)
open RegExpTemplate (Frame library native text)
open RegExpSpace (initial)
open RegExpSpaceClass (program spelling accepts whole result)

def rx := initial.nodes.length
def frame (b : Bool) : Frame := ⟨rx,spelling b,[103],program b⟩
def ops (b : Bool) := (library (frame b)).exec
def live (n : Nat) := (initial.allocate (RegExpWord.slot (.ofNat n))).2
def entered := live 0
def array (u : Nat) := RegExpCore.array 1 [u] 0 (whole 0 u)
def matched (n u : Nat) := ((live n).allocate (array u)).2
def idx := rx+1

theorem fresh : initial.node rx = none ∧ entered.node rx = some StringFlags.literal ∧
    (live 1).node idx = none :=
  ⟨rfl,rfl,rfl⟩

theorem preserved (u : Nat) (ok : initial.node j = some o) :
    entered.node j = some o ∧ (matched 0 u).node j = some o :=
  let prior := Heap.allocate_preserves ok (RegExpWord.slot (.ofNat 0))
  ⟨prior,Heap.allocate_preserves prior _⟩

theorem allowed (small : u < 65536) : Strings.allowed [u] = true ∧
    ∀ b, RegExpUnicode.allowed (program b).code [u] = true := by
  have k : decide (u < 65536) = true := decide_eq_true small
  constructor
  · rw [Strings.allowed,List.all_cons]
    rw [k];rfl
  intro b
  rw [RegExpUnicode.allowed,RegExpUnicode.checked,List.all_cons]
  rw [k];rfl

def next (b : Bool) (u : Nat) (h : World) (n : Nat)
    (hit : Option RegExpCore.Hit) (out : Option ObjectId) (t : World) :=
  RegExpExec.Read (ops b) h rx RegExpExec.execKey
      (.normal (.object StringMatchIterator.builtinExec),h) ∧
  Get (native (frame b)).getter h rx RegExpExec.lastKey (.object rx)
      (native (frame b)).fuel (.normal (.primitive (.number (.ofNat n))),h) ∧
  (program b).Found [u] (.ofNat n) hit ∧
  RegExpUnicode.forward hit = true ∧
  RegExpNames.publish (native (frame b)) (program b) [u] rx hit h = some (.normal out,t)

theorem invoked (small : u < 65536) (ok : next b u h n hit out t) :
    RegExpExec.Executes (ops b) h rx [u] (.normal out,t) := by
  apply RegExpExec.run_iff.mp
  apply (RegExpTemplate.intrinsic (x := frame b) ok.1).mpr
  obtain ⟨_,read,found,good,write⟩ := ok
  exact ⟨(allowed small).2 b,.normal read (.normal (Strings.coerce_iff.mp rfl)
    ⟨hit,found,good,(RegExpNames.publish_iff (p := program b) (show 0 < Arrays.maxLength by decide)).mp write⟩)⟩

theorem first_miss (small : u < 65536) (no : accepts b u = false) :
    RegExpExec.Executes (ops b) entered rx [u] (.normal none,entered) := by
  have found := RegExpSpaceClass.first b u
  rw [result,no] at found
  exact invoked (n := 0) (hit := none) small
    ⟨RegExpExec.read_iff.mp rfl,get_iff.mpr rfl,found,rfl,rfl⟩

theorem first_hit (small : u < 65536) (yes : accepts b u = true) :
    RegExpExec.Executes (ops b) entered rx [u] (.normal (some idx),matched 1 u) := by
  have found := RegExpSpaceClass.first b u
  rw [result,yes] at found
  exact invoked (n := 0) (hit := some (whole 0 u)) small
    ⟨RegExpExec.read_iff.mp rfl,get_iff.mpr rfl,found,rfl,rfl⟩

theorem final_miss (b : Bool) (small : u < 65536) :
    RegExpExec.Executes (ops b) (matched 1 u) rx [u] (.normal none,matched 0 u) :=
  invoked (n := 1) (hit := none) small
    ⟨RegExpExec.read_iff.mp rfl,get_iff.mpr rfl,RegExpSpaceClass.finished b u,rfl,rfl⟩

end JsProof.Test262.RegExpSpaceLoop
