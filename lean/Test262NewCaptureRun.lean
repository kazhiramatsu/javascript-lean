import Test262NewCaptureRealm

/-!
Different visibility of local x/result and global ref/argz is projected by entering and leaving a single frame. The captures occur before the constructed object's properties are inspected. Only successful assertions are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NewCapture
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action construct Constructed collect Collected single)
open RelationOrder (Store State bind write read reference key num)
open GeneratorMeta (unpack repack ascii)
open LiteralMethod (Probe)

structure Result where
  heap : Store
  probes : List Probe

def enter (strict wrapped : Bool) : Store :=
  let h := RelationOrder.initial (!strict)
  if wrapped then
    let (i,t) := h.allocate (GeneratorMeta.fn 10 "fn" 0)
    bind t "fn" (.object i)
  else h

def leave (h t : Store) (wrapped : Bool) :=
  if wrapped then {t with extra := {t.extra with env := h.extra.env}} else t

def saved (strict wrapped : Bool) (field arg a b : Nat) : Option Result := do
  let h := enter strict wrapped
  let (f,t) := RelationOrder.closure h (.field "foo" (.number (.ofNat field)))
  let u := bind t "x" (.object f)
  let (.normal obj,w) ← savedCall u (num arg) | none
  let v := bind w "result" (.object obj)
  let x ← RelationOrder.lookup v "x"
  let .object id ← RelationOrder.lookup v "result" | none
  let (.normal y,last) ← read v id (key "foo") | none
  pure ⟨leave h last wrapped,[.same x (num a),.same y (num b)]⟩

def lookupXIsObject (h : Store) := ∃ i, RelationOrder.lookup h "x" = some (.object i)

theorem localScope {strict wrapped field arg a b r} (ok : saved strict wrapped field arg a b = some r) :
    ∃ h obj t, lookupXIsObject h ∧
    Constructed ops h readsX (capture (num arg)) (.normal obj,t) ∧
    (wrapped = true → r.heap.extra.env = (enter strict true).extra.env) := by
  obtain ⟨⟨ans,t⟩,ran,ok⟩ := unpack ok
  cases ans with
  | normal obj =>
    obtain ⟨x,_,ok⟩ := unpack ok
    obtain ⟨v,_,ok⟩ := unpack ok
    cases v with
    | object _ =>
      obtain ⟨⟨answer,last⟩,_,ok⟩ := unpack ok
      cases answer with
      | normal _ =>
        cases ok
        refine ⟨_,obj,t,?_,Objects.CallSequence.construct_iff.mp ran,?_⟩
        · exact ⟨_,RelationOrder.binding ..⟩
        · intro yes; subst wrapped; rfl
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok

def rejectedObject (strict : Bool) : Option Result := do
  let (id,t) := (enter strict false).allocate {prototype := some 9}
  let h := bind t "x" (.object id)
  let array ← RelationOrder.root "Array"
  let (.typeError,w) ← savedCall h (.object array) | none
  let now ← RelationOrder.lookup w "x"
  pure ⟨w,[.throws .typeError,.same now (.object array)]⟩

def rejectedPrimitive (strict : Bool) (initial arg a b : Nat) : Option Result := do
  let h := enter strict false
  let ready := bind (bind h "ref" .undef) "argz" .undef
  let localState := bind ready "x" (num initial)
  let x ← RelationOrder.lookup localState "x"
  let t := bind localState "ref" x
  let (.typeError,w) ← construct ops t readsX (two (num arg)) | none
  let early ← RelationOrder.lookup w "ref"
  let late ← RelationOrder.lookup w "argz"
  let u := {w with extra := {w.extra with env := [("ref",early),("argz",late)]}}
  pure ⟨u,[.throws .typeError,.same early (num a),.same late (num b)]⟩

def execute (strict : Bool) : Program → Option Result
  | .saved wrapped field arg a b => saved strict wrapped field arg a b
  | .object => rejectedObject strict
  | .primitive x v a b => rejectedPrimitive strict x v a b
  | .other n => do
    let h ← Foreign.run strict n
    let .object f ← RelationOrder.lookup h "otherParseInt" | none
    let kind := if Foreign.callable f then GeneratorMeta.str "function" else GeneratorMeta.str "object"
    pure ⟨h,[.same kind (GeneratorMeta.str "function"),
      .throws .typeError,.throws .typeError]⟩

def Runs (strict : Bool) (p : Program) (r : Result) :=
  execute strict p = some r ∧ ∀ probe ∈ r.probes, Probe.Holds probe

def succeeds (strict : Bool) (p : Program) :=
  match execute strict p with
  | none => false
  | some r => LiteralMethod.matchesAll r.probes

theorem succeeds_iff {strict p} : succeeds strict p = true ↔ ∃ r, Runs strict p r := by
  constructor
  · intro ok
    unfold succeeds at ok
    split at ok
    next => cases ok
    next r ran => exact ⟨r,ran,LiteralMethod.every.mp ok⟩
  · rintro ⟨r,ran,all⟩
    rw [succeeds,ran]
    exact LiteralMethod.every.mpr all

theorem invalidObject (strict : Bool) :
    ∃ r, Runs strict .object r ∧ RelationOrder.lookup r.heap "x" = some (.object 2) := by
  cases strict <;> exact ⟨_,⟨rfl,LiteralMethod.every.mp rfl⟩,rfl⟩

theorem invalidPrimitive (strict : Bool) (x v : Nat) :
    ∃ r, Runs strict (.primitive x v x v) r ∧
      RelationOrder.lookup r.heap "x" = none ∧ RelationOrder.lookup r.heap "ref" = some (num x) ∧
      RelationOrder.lookup r.heap "argz" = some (num v) := by
  have checked (n : Nat) : Probe.Holds (.same (num n) (num n)) := rfl
  cases strict <;>
    refine ⟨_,⟨rfl,?_⟩,rfl,rfl,rfl⟩ <;>
    intro probe member <;>
    change probe ∈ [Probe.throws .typeError,.same (num x) (num x),.same (num v) (num v)] at member
  all_goals
    cases member with
    | head => rfl
    | tail _ m =>
      cases m with
      | head => exact checked x
      | tail _ last => cases last with
        | head => exact checked v
        | tail _ nil => cases nil

end JsProof.Test262.NewCapture
