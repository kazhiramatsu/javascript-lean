import Test262SmSuperDispatchObserve

/-!
Ordinary base construction for a single receiver assignment. Resolve newTarget.prototype, allocate a fresh object, execute the real [[Set]] and retain its effects. Reads use ordinary [[Get]] and SameValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperOnce
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

-- Assign a data property to the new receiver, not to newTarget.
def body (k : Key) (v : V) : FunctionNew.Base.Body Unit := fun i h => do
  let some (.normal true,t) := Objects.set deny h i k v (.object i) h.nodes.length | none
  pure (.normal .undef,t)

def Write (k : Key) (v : V) (h : Store) (i : Nat) (t : Store) :=
  Objects.Set deny h i k v (.object i) h.nodes.length (.normal true,t)

theorem body_iff {k v i h out} :
    body k v i h = some out ↔ ∃ t, Write k v h i t ∧ out = (.normal .undef,t) := by
  constructor
  · intro ok
    unfold body at ok
    cases hit : Objects.set deny h i k v (.object i) h.nodes.length with
    | none => rw [hit] at ok;cases ok
    | some r =>
      rw [hit] at ok
      cases r with
      | mk c t =>
        cases c with
        | normal b => cases b <;> cases ok;exact ⟨_,Objects.set_iff.mpr hit,rfl⟩
        | _ => cases ok
  · rintro ⟨t,write,rfl⟩
    unfold body
    rw [Objects.set_iff.mp write]
    rfl

def builder (k : Key) (v : V) : Build :=
  TargetSuper.build (fun _ _ _ => body k v)

def Built (k : Key) (v : V) (h : Store) (n i : Nat) (t : Store) :=
  FunctionNew.Base.Constructed deny (body k v) 0 n h.nodes.length h (.normal (.object i),t)

theorem built_iff {k v h f xs n i t} :
    builder k v h f xs n = some (i,t) ↔ Built k v h n i t := by
  unfold builder TargetSuper.build
  constructor
  · intro done
    refine FunctionNew.Base.construct_iff.mp ?_
    cases ran : FunctionNew.Base.construct deny (body k v) 0 n h.nodes.length h with
    | none => rw [ran] at done;cases done
    | some out =>
      rw [ran] at done
      cases out with
      | mk c u =>
        cases c with
        | normal a => cases a <;> cases done;rfl
        | _ => cases done
  · intro ran
    rw [FunctionNew.Base.construct_iff.mpr ran]
    rfl

theorem Built.effects {k v h n i t} (b : Built k v h n i t) :
    ∃ proto fresh,
      Get deny h n (key "prototype") (.object n) h.nodes.length (.normal proto,h) ∧
      h.allocate (FunctionNew.Base.fresh 0 proto) = (i,fresh) ∧
      h.node i = none ∧ fresh.node i = some (FunctionNew.Base.fresh 0 proto) ∧
      Write k v fresh i t := by
  have extract : ∀ out, FunctionNew.Base.Constructed deny (body k v) 0 n h.nodes.length h out →
      out = (.normal (.object i),t) →
      ∃ proto fresh,
        Get deny h n (key "prototype") (.object n) h.nodes.length (.normal proto,h) ∧
        h.allocate (FunctionNew.Base.fresh 0 proto) = (i,fresh) ∧
        h.node i = none ∧ fresh.node i = some (FunctionNew.Base.fresh 0 proto) ∧
        Write k v fresh i t := by
    intro out actual equal
    cases actual with
    | entered read allocated action =>
      obtain ⟨_,effect,rfl⟩ := body_iff.mp action
      cases equal
      cases SmSuperDispatch.unchanged read
      have new := FunctionNew.Base.entered_at allocated
      exact ⟨_,_,read,allocated,new.1,new.2.1,effect⟩
    | _ => cases equal
  exact extract _ b rfl

def observe (h : Store) (i : Nat) (k : Key) (v : V) :=
  match Objects.get deny h i k (.object i) h.nodes.length with
  | some (.normal found,_) => Properties.same found v
  | _ => false

def Observed (h : Store) (i : Nat) (k : Key) (v : V) :=
  ∃ w, Get deny h i k (.object i) h.nodes.length (.normal w,h) ∧ Properties.same w v = true

theorem observed_iff {h i k v} : observe h i k v = true ↔ Observed h i k v := by
  unfold observe
  constructor
  · intro checked
    cases found : Objects.get deny h i k (.object i) h.nodes.length with
    | none => rw [found] at checked;cases checked
    | some r =>
      rw [found] at checked
      cases r with
      | mk c t =>
        cases c with
        | normal w =>
          have hit := get_iff.mpr found
          cases SmSuperDispatch.unchanged hit
          exact ⟨w,hit,checked⟩
        | _ => cases checked
  · rintro ⟨_,hit,checked⟩
    rw [get_iff.mp hit];exact checked

end JsProof.Test262.SmSuperOnce
