import Test262SmSuperSpreadCtor

/-!
The default derived constructor forwards its incoming list directly. Changing Array.prototype[Symbol.iterator] cannot affect this path. Record the actual write and the exact one-allocation postcondition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSpread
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

open Objects.Iteration

-- A fresh generator reference is stored on Array.prototype. The model
-- observes its identity, property flags and throwing body, but no metadata.
def poison : Nat := initial.nodes.length
def dormant := (initial.allocate {prototype:=some 1}).2
def hidden : Store := dormant.setNode 4 (arrayProto.put symbol (.data (.object poison) true false true))

structure Changed : Prop where
  allocated : initial.node poison = none
  old : Get deny initial 4 symbol (.object 4) 1 (.normal (.object 5),initial)
  write : Objects.Set deny dormant 4 symbol (.object poison) (.object 4) 1 (.normal true,hidden)
  new : Get deny hidden 4 symbol (.object 4) 1 (.normal (.object poison),hidden)
  live : hidden.node poison = some {prototype:=some 1}

theorem changed : Changed := by
  exact ⟨initial.allocate_fresh {prototype:=some 1},get_iff.mpr rfl,Objects.set_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

-- A would-be spread over the changed method is outside the ordinary
-- array-iterator route, including when there are no arguments to emit.
theorem poisoned {h i} (got : Indexed.read h i symbol = some (.object poison)) (n) :
    spread h i n = none := by
  unfold spread
  have missing : method h i symbol 5 = false := by unfold method;rw [got];rfl
  rw [missing];rfl

def plan (p fn : Nat) (ns : List Nat) : SmSuperDispatch.Plan :=
  ⟨fn,fun f => if f = p then some true else none,builder false ns⟩

def send (p fn : Nat) (ns : List Nat) (xs : List V) (h : Store) : Option (Nat × Store) := do
  guard (SmSuperOnce.linked fn p ⟨h,none⟩)
  builder false ns h p xs fn

def Sent (p fn : Nat) (ns : List Nat) (xs : List V) (h : Store) (i : Nat) (t : Store) :=
  TargetSuper.parent fn ⟨h,none⟩ = (.ok p,⟨h,none⟩) ∧ Built false ns h xs fn i t

theorem send_iff {p fn ns xs h i t} :
    send p fn ns xs h = some (i,t) ↔ Sent p fn ns xs h i t := by
  constructor
  · intro ok
    obtain ⟨_,link,done⟩ := unpack ok
    exact ⟨SmSuperOnce.linked_iff.mp (guarded link),build_iff.mp done⟩
  · rintro ⟨link,done⟩
    refine repack (x:=()) ?_ (build_iff.mpr done)
    rw [SmSuperOnce.linked_iff.mpr link];rfl

theorem resolves {p fn h} (seen : TargetSuper.parent fn ⟨h,none⟩ = (.ok p,⟨h,none⟩))
    (ns : List Nat) :
    SmSuperDispatch.Resolves (plan p fn ns) ⟨h,none⟩ p true := by
  unfold TargetSuper.parent at seen
  dsimp only at seen
  cases node : h.node fn with
  | none => rw [node] at seen; cases seen
  | some o =>
    rw [node] at seen
    cases o with
    | mk proto _ _ =>
      cases proto with
      | none => cases seen
      | some =>
        cases seen
        exact ⟨_,node,rfl,by unfold plan; dsimp only; rw [ite_eq_left rfl]⟩

theorem Sent.forwarded {p fn ns xs h i t} (ok : Sent p fn ns xs h i t) :
    SmSuperDispatch.Invoked (plan p fn ns) .implicit xs fn ⟨h,none⟩ (.normal i,⟨t,none⟩) ∧
    Matches xs ns ∧
    ∃ proto, Get deny h fn (key "prototype") (.object fn) h.nodes.length (.normal proto,h) ∧
      h.allocate (FunctionNew.Base.fresh 0 proto) = (i,t) ∧ h.node i = none := by
  obtain ⟨checked,proto,fresh,read,alloc,absent,same⟩ := ok.2.effects
  change t = fresh at same
  cases same
  exact ⟨SmSuperDispatch.forwards (resolves ok.1 ns) ((build_iff (f:=p)).mpr ok.2) .implicit,
    checked,proto,read,alloc,absent⟩

-- Neither method lookup nor a generator-resume operation is part of
-- a default forwarding call. A new receiver is the only allocation.
theorem Sent.preserved {p fn ns xs h i t} (ok : Sent p fn ns xs h i t) :
    t.nodes.length = h.nodes.length+1 ∧ ∀ j o, h.node j = some o → t.node j = some o := by
  obtain ⟨proto,_,alloc,_⟩ := ok.forwarded.2.2
  cases alloc
  refine ⟨?_,fun _ _ old => Heap.allocate_preserves old _⟩
  change (h.nodes ++ [_]).length = _
  simp only [List.length_append,List.length_cons,List.length_nil]

end JsProof.Test262.SmSuperSpread
