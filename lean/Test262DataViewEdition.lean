import Test262DataViewEditionRead

/-! A counterexample to an assertion in a different edition of the
suite. This is a diagnostic and never a positive test result. The
specific allowed resource schedule here supplies every allocation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewEdition
open Objects DataViews Resizable TypedArrayBrands
open DataViewResize (Setup bufferId receiver capacity)

structure Finding where
  getter : Getter
  bufferLength : Nat
  offset : Nat
  count : Option Nat
  deriving Repr, Lean.ToExpr, DecidableEq

def point (s : Setup) (b : Block) (key : Getter) : Finding :=
  ⟨key,b.size,s.offset,s.count⟩

def use (update current : Option Nat) := update.orElse fun _ => current

def walk (s : Setup) : Block → Option Nat → List Action → Option Finding
  | _,_,[] => none
  | b,_,.declare x :: rest => walk s b x rest
  | b,x,.resize n yes no :: rest =>
    let (ok,t) := resize bufferId b n true
    walk s t (use (if ok then yes else no) x) rest
  | b,x,.inspect key literal :: rest =>
    match use literal x with
    | none => none
    | some expected =>
      match get s.slots (capacity b) receiver key with
      | .ok value =>
        if Properties.same value (number expected) then walk s b x rest else none
      | .error .bounds =>
        if expected = 0 ∧ key ≠ .buffer ∧ b.size < s.endByte then some (point s b key) else none
      | .error _ => none

inductive Diverges (s : Setup) : Block → Option Nat → List Action → Finding → Prop where
  | declare : Diverges s b y rest d → Diverges s b x (.declare y :: rest) d
  | resize : Resize bufferId b n true (ok,t) →
      Diverges s t (use (if ok then yes else no) x) rest d →
      Diverges s b x (.resize n yes no :: rest) d
  | same : use literal x = some expected → get s.slots (capacity b) receiver key = .ok (number expected) →
      Diverges s b x rest d → Diverges s b x (.inspect key literal :: rest) d
  | bounds : use literal x = some 0 → key ≠ .buffer → b.size < s.endByte →
      get s.slots (capacity b) receiver key = .error .bounds →
      Diverges s b x (.inspect key literal :: rest) (point s b key)

variable {s : Setup} {b : Block} {x : Option Nat} {steps : List Action} {d : Finding}

theorem walk_sound (found : walk s b x steps = some d) : Diverges s b x steps d := by
  induction steps generalizing b x with
  | nil => cases found
  | cons a rest ih =>
    cases a with
    | declare y => exact .declare (ih found)
    | resize n yes no =>
      rw [walk] at found
      cases step : resize bufferId b n true with
      | mk ok t =>
        rw [step] at found
        exact .resize (resize_iff.mp step) (ih found)
    | inspect key literal =>
      rw [walk] at found
      cases reference : use literal x with
      | none => rw [reference] at found;cases found
      | some expected =>
        rw [reference] at found
        dsimp only at found
        cases actual : get s.slots (capacity b) receiver key with
        | ok value =>
          rw [actual] at found
          dsimp only at found
          split at found
          · rename_i same
            rw [(Properties.same_iff ..).mp same] at actual
            exact .same reference actual (ih found)
          · cases found
        | error why =>
          rw [actual] at found
          cases why <;> try cases found
          dsimp only at found
          split at found
          · rename_i bad
            obtain ⟨rfl,numeric,out⟩ := bad
            cases found
            exact .bounds reference numeric out actual
          · cases found

theorem Diverges.exhibits (bad : Diverges s b x steps d) :
    ∃ t, d = point s t d.getter ∧ d.getter ≠ .buffer ∧ d.bufferLength < s.endByte ∧
      get s.slots (capacity t) receiver d.getter = .error .bounds ∧
      get s.slots (capacity t) receiver d.getter ≠ .ok (number 0) ∧
      Failure.bounds.error = .typeError := by
  induction bad with
  | declare _ ih | resize _ _ ih | same _ _ _ ih => exact ih
  | @bounds _ _ key block _ _ numeric out wrong =>
    refine ⟨block,rfl,numeric,out,wrong,?_,rfl⟩
    change get s.slots (capacity block) receiver key ≠ _
    rw [wrong];intro impossible;cases impossible

def diagnose (p : Program) :=
  if p.setup.valid && decide (p.tag = Assignments.ascii "function")
  then walk p.setup p.setup.block none p.body else none

theorem sound {p : Program} (found : diagnose p = some d) :
    p.setup.valid = true ∧ p.tag = Assignments.ascii "function" ∧
    Diverges p.setup p.setup.block none p.body d := by
  rw [diagnose] at found
  split at found
  · rename_i ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1,ok.2,walk_sound found⟩
  · cases found

def Mismatch (d : Finding) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.setup.valid = true ∧ p.tag = Assignments.ascii "function" ∧
    Diverges p.setup p.setup.block none p.body d

theorem mismatch_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (found : diagnose program = some d) (strict : Bool) : Mismatch d strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,sound found⟩

end JsProof.Test262.DataViewEdition
