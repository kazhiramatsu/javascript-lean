import Test262StringCustomMethods

/-! Separate initial data definitions, ordinary member assignments and
inherited assignments before construction. For a prototype write the
property is looked up once at assignment and again for allocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.StringCustom
open Objects
open StringScripts (World getter proto)
open Objects.Strings
open StringFactory (keys)
open StringOverride (declare Declared)

inductive Base where
  | literal (fields : List Member)
  | function
  | instanceValue (field : Member)
  deriving Lean.ToExpr

def create (h : World) : Base → Option (ObjectId × Frame)
  | .literal fields => do
    let (i,t) := h.allocate (proto 0)
    return (i,← install .literal i ⟨t,[]⟩ fields)
  | .function =>
    let (fn,_,t) := declare h
    some (fn,⟨t,[]⟩)
  | .instanceValue item => do
    let (fn,_,t) := declare h
    let (p,u) ← Factory.read getter keys t fn
    let f ← install .assignment p ⟨u,[]⟩ [item]
    let (i,w) ← Factory.enter getter keys f.heap fn
    return (i,⟨w,f.methods⟩)

inductive Created (h : World) : Base → ObjectId → Frame → Prop where
  | literal : h.allocate (proto 0) = (i,t) → h.node i = none →
      Installed .literal i ⟨t,[]⟩ fields f → Created h (.literal fields) i f
  | function : Declared h fn p t → Created h .function fn ⟨t,[]⟩
  | instanceValue {f : Frame} : Declared h fn target t →
      Factory.Read getter keys t fn p u → Installed .assignment p ⟨u,[]⟩ [item] f →
      Factory.Entered getter keys f.heap fn i w →
      Created h (.instanceValue item) i ⟨w,f.methods⟩

theorem created (ok : create h b = some (i,f)) : Created h b i f := by
  cases b with
  | literal fields =>
    obtain ⟨_,installedFields,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .literal rfl (h.allocate_fresh (proto 0)) (installed installedFields)
  | function => cases ok;exact .function (StringOverride.declared rfl)
  | instanceValue item =>
    obtain ⟨⟨p,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨mid,written,tail⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨_,w⟩,ran,last⟩ := Assign.bind_some_iff.mp tail
    cases last
    exact .instanceValue (StringOverride.declared rfl) (Factory.read_iff.mp read)
      (installed written) (Factory.enter_iff.mp ran)

def setup (base : Base) (updates : List Member) := do
  let (i,f) ← create StringOverride.initial base
  let t ← install .assignment i f updates
  return (i,t)

theorem prepared (ok : setup b updates = some (i,t)) :
    ∃ f, Created StringOverride.initial b i f ∧ Installed .assignment i f updates t := by
  obtain ⟨⟨j,f⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,writes,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨f,created hit,installed writes⟩

end JsProof.Test262.StringCustom
