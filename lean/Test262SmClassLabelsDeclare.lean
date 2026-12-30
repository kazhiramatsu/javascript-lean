import Test262SmClassLabelsState

/-!
Resolve superclass and prototype identities from prior bindings. An anonymous class assigned to tmp.value receives an empty name before any static redefinition. Perform the property write and retain the same constructor identity for the outer lexical binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLabels
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


abbrev Parent := ClassDefinition.Parent

def heritage (s : World) : Option String → Option Parent
  | none => some TargetSuper.origin
  | some label => do
    let i ← lookup label s.labels
    let p ← dataFn s.heap i (key "prototype")
    pure ⟨i,some p⟩

theorem heritage_read {s label par} (ok : heritage s (some label) = some par) :
    ∃ i p, lookup label s.labels = some i ∧ par = ⟨i,some p⟩ ∧
      TargetSuper.extendsFrom s.heap i p := by
  obtain ⟨i,site,a⟩ := unpack ok
  obtain ⟨p,read,eq⟩ := unpack a
  cases eq
  exact ⟨i,p,site,rfl,TargetSuper.heritage (get_iff.mp (Indexed.get_data (dataFn_iff.mp read) deny))⟩

def Layout.name (d : Layout) := if d.form = .assignment then "" else d.label

def startClass (s : World) (d : Layout) (p : Parent) :=
  {s with heap := TargetSuper.fresh p d.name 0 s.heap}

theorem anonymous {s : World} {d : Layout} (assignment : d.form = .assignment) (p : Parent) :
    let c := s.heap.nodes.length+1
    let h := (startClass s d p).heap
    Get deny h c (key "name") (.object c) 1 (.normal (str ""),h) := by
  have ctor := (TargetSuper.materialized p d.name 0 s.heap).2.2.2.1
  refine ⟨_,.own (d:=.data (str "") false false true) ctor ?_,.data⟩
  unfold Layout.name
  rw [ite_eq_left assignment]
  rfl

def write (s : World) (i : Nat) : Option World := do
  let t ← s.tmp
  let (.normal true,h) ← Objects.set deny s.heap t (key "value") (.object i)
    (.object t) s.heap.nodes.length | none
  pure {s with heap := h}

def Wrote (s : World) (i : Nat) (t : World) :=
  ∃ x h, s.tmp = some x ∧ Objects.Set deny s.heap x (key "value") (.object i)
    (.object x) s.heap.nodes.length (.normal true,h) ∧ t = {s with heap:=h}

theorem write_iff {s i t} : write s i = some t ↔ Wrote s i t := by
  constructor
  · intro ok
    obtain ⟨x,ref,a⟩ := unpack ok
    obtain ⟨⟨out,h⟩,ran,done⟩ := unpack a
    cases out with
    | normal v =>
      cases v <;> cases done
      exact ⟨x,h,ref,set_iff.mpr ran,rfl⟩
    | _ => cases done
  · rintro ⟨_,_,ref,ran,rfl⟩
    exact repack ref (repack (set_iff.mp ran) rfl)

def bindName (s : World) (label : String) (c : Nat) :=
  {s with labels := (label,c)::s.labels}

theorem bound (s label c) : lookup label (bindName s label c).labels = some c := by
  change (if label = label then some c else _) = _
  rw [ite_eq_left rfl]

def storeIf (d : Layout) (t : World) (c : Nat) : Option World :=
  if d.form = .assignment then write t c else some t

def declare (s : World) (d : Layout) : Option World := do
  guard (lookup d.label s.labels).isNone
  let p ← heritage s d.parent
  let t ← install s.heap.nodes.length (startClass s d p) d.fields
  let c := s.heap.nodes.length+1
  let u ← storeIf d t c
  pure (bindName u d.label c)

def Declared (s : World) (d : Layout) (r : World) :=
  (lookup d.label s.labels).isNone = true ∧ ∃ p t u, heritage s d.parent = some p ∧
    Installed s.heap.nodes.length (startClass s d p) d.fields t ∧
    (if d.form = .assignment then Wrote t (s.heap.nodes.length+1) u else t = u) ∧
    r = bindName u d.label (s.heap.nodes.length+1)

theorem declare_iff {s d r} : declare s d = some r ↔ Declared s d r := by
  constructor
  · intro ok
    obtain ⟨_,gate,a⟩ := unpack ok
    obtain ⟨p,parent,b⟩ := unpack a
    obtain ⟨t,fields,c⟩ := unpack b
    obtain ⟨u,store,done⟩ := unpack c
    cases done
    refine ⟨guarded gate,p,t,u,parent,install_iff.mp fields,?_,rfl⟩
    unfold storeIf at store
    split at store
    next yes => rw [ite_eq_left yes];exact write_iff.mp store
    next no => rw [ite_eq_right no];exact Option.some.inj store
  · rintro ⟨gate,p,t,u,parent,fields,store,rfl⟩
    refine repack (held gate) (repack parent (repack (install_iff.mpr fields) ?_))
    refine repack (x:=u) ?_ rfl
    unfold storeIf
    split at store
    next yes =>
      rw [ite_eq_left yes]
      exact write_iff.mpr store
    next no =>
      rw [ite_eq_right no,store]

end JsProof.Test262.SmClassLabels
