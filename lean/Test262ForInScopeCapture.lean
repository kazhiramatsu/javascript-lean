import Test262ForInScopeLaws
import Test262ForInOrderSetup

/-!
Capture the actual enumerated names, preserving the inputs' object
creation order. One client stores closures under dynamic properties on
a separate object. Another uses two global variables and short-circuit
disjunction. The first disjunct of the second assertion fails, so the
second probe is evaluated one more time.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInScope
open JsProof.Values (Text)
open GeneratorMeta (ascii key str Store)
open ForOf.Lexical (Atom Site Place Probe Answer State Memory Closure collect globals temporary
  evaluate enter initializePattern statement shared lexical perform prepare)

def receiver : Store := ⟨[{prototype := some 1},{},{},{},{}],()⟩

def three : Option (List Text) := do
  let h : Store := ⟨[{}],()⟩
  let v := ForOf.Lexical.num 1
  let t ← ForInOrder.write h (ascii "a") v
  let u ← ForInOrder.write t (ascii "b") v
  let w ← ForInOrder.write u (ascii "c") v
  enumerate w 5

def associate : Store → List Text → Nat → Option Store
  | h,[],_ => some h
  | h,k::ks,i => do
    let t ← ForInOrder.write h k (.object (i+2))
    associate t ks (i+1)

def fill (h : Store) (m : Memory) (i : Nat) :
    List Text → Option (Store × Memory × List Closure)
  | [] => some (h,m,[])
  | k::ks => do
    let cell := m.fresh [] false
    let next := m.bind false (text k)
    let t ← ForInOrder.write h k (.object (i+2))
    let (u,memory,fs) ← fill t next (i+1) ks
    pure (u,memory,⟨cell,.returning⟩::fs)

theorem separated (h : Store) (m : Memory) (i : Nat) (keys : List Text) :
    fill h m i keys = (associate h keys i).map (fun t => (t,collect [] false m (keys.map text))) := by
  induction keys generalizing h m i with
  | nil => rfl
  | cons k ks ih =>
    rw [fill,associate]
    cases appended : ForInOrder.write h k (.object (i+2)) with
    | none => rfl
    | some t =>
      dsimp only [Bind.bind,Option.bind]
      rw [ih]
      cases associate t ks (i+1) <;> rfl

def lookup : List Closure → Nat → Option Closure
  | [],_ => none
  | f::_,0 => some f
  | _::fs,n+1 => lookup fs n

def call (h : Store) (frames : Memory × List Closure) (name : String) :
    Option (List Answer) := do
  let (.normal (.object (id+2)),_) ←
    Objects.get ForInOrder.inert h 0 (key name) (.object 0) 2 | none
  let _ ← lookup frames.2 id
  let (.normal (.object (i+2)),_) ←
    Objects.get ForInOrder.inert h 0 (key name) (.object 0) 2 | none
  let f ← lookup frames.2 i
  let result ← f.invoke frames.1
  pure [.normal (str "function"),result]

def members : Option (List Answer) := do
  let keys ← three
  let (h,fs) ← fill receiver {outside := .tdz} 0 keys
  let a ← call h fs "a"
  let b ← call h fs "b"
  let c ← call h fs "c"
  pure (a ++ b ++ c)

def memberResults : List Answer := [.normal (str "function"),.normal (str "a"),
  .normal (str "function"),.normal (str "b"),.normal (str "function"),.normal (str "c")]

theorem original_keys : three = some [ascii "a",ascii "b",ascii "c"] := rfl

theorem functions : members = some memberResults := rfl

def two : Option (List Text) :=
  enumerate ⟨[{prototype := some 1,properties := [(key "a",.fresh (ForOf.Lexical.num 0)),
    (key "b",.fresh (ForOf.Lexical.num 0))]},{}],()⟩ 5

def alternatives (f : Closure) (h : Memory) : Option (Bool × Nat) := do
  let .normal a ← f.invoke h | none
  if a = str "a" then pure (true,1) else do
    let .normal b ← f.invoke h | none
    pure (decide (b = str "b"),2)

structure Checks where
  distinct : Bool
  first : Bool
  second : Bool
  firstCalls : Nat
  secondCalls : Nat
  deriving DecidableEq

def testPair (h : Memory) (fs : List Closure) : Option Checks := do
  let table := fs.foldl ForOf.Lexical.bindNext []
  let someF ← ForOf.Lexical.atIndex table 0
  let someG ← ForOf.Lexical.atIndex table 1
  let .normal a ← someF.invoke h | none
  let .normal b ← someG.invoke h | none
  let (yes,n) ← alternatives someF h
  let (valid,m) ← alternatives someG h
  pure ⟨decide (a ≠ b),yes,valid,n+1,m+1⟩

def pairs (outside : Atom) : Option Checks := do
  let names ← two
  let (memory,fs) := collect globals false {outside := .initialized outside} (names.map text)
  testPair memory fs

theorem first_then_second (outside : Atom) :
    pairs outside = some ⟨true,true,true,2,3⟩ := rfl

def tdz (immutable : Bool) (outside : Atom) :=
  ForOf.Lexical.Action.observe (.tdz immutable outside)

theorem before_object (immutable : Bool) (outside : Atom) :
    tdz immutable outside = some [.referenceError] :=
  ForOf.Lexical.shadow_before_iteration immutable outside

end JsProof.Test262.ForInScope
