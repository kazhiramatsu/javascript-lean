import Test262StringBoundSplitRoutes

/-! Both runs share a fresh global and every operation up to the store.
An extra prototype level represents the host's global only on the
inspected keys. No claim is made about unobserved host properties. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundSplit
open StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

open StringSplitOrder (Methods)


def bridge : ObjectId := initial.nodes.length

def linked : World :=
  let g := (initial.node globalId).getD {}
  let h := (initial.allocate (proto 0)).2
  h.setNode globalId {g with prototype := some bridge}

theorem linked_initial :
    (∃ g, linked.node globalId = some g ∧ g.prototype = some bridge ∧
          g.extensible = true ∧ g.own objectText = none) ∧
    linked.node bridge = some (proto 0) ∧ bridge ≠ 0 ∧
    Search linked globalId objectText 3 (some inherited) ∧
    Search linked globalId Tagging.tagKey 3 none ∧ Resolved linked owners :=
  ⟨⟨_,rfl,rfl,rfl,rfl⟩,rfl,by decide,search_iff.mpr rfl,search_iff.mpr rfl,resolved rfl⟩

def prepare (p : Program) : Option Frame := do
  let a ← declareAll linked (p.names.methodId :: p.names.rest)
  let (i,b) ← install a .split
  let h ← place b (key p.names.methodId) (.object i)
  let (l,t,ms) ← StringSplitOrder.load h [] (literal p.amount)
  let u ← place t (key p.names.limit) l
  return ⟨i,l,ms,u⟩

def Prepared (p : Program) (f : Frame) :=
  ∃ a b h t,
    (∀ strict, Declared strict linked (p.names.methodId :: p.names.rest) a) ∧
    Installed a .split f.wrapper b ∧
    (∀ strict, Placed strict b (key p.names.methodId) (.object f.wrapper) h) ∧
    StringSplitOrder.Loaded h [] (literal p.amount) f.limit t f.methods ∧
    (∀ strict, Placed strict t (key p.names.limit) f.limit f.heap)

theorem prepared (ok : prepare p = some f) : Prepared p f := by
  obtain ⟨a,decl,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,b⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨h,boundVar,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨l,t,ms⟩,obj,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,limit,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨a,b,h,t,fun strict => declared decl strict,installed made,fun strict => placed boundVar strict,
    StringSplitOrder.loaded obj,fun strict => placed limit strict⟩

def alternatives (f : Frame) : Option World := do
  let o ← f.heap.node globalId
  guard (decide (o.own objectText = none))
  let w ← assign f.heap
  guard (RegExpMatch.resolve f.heap eqReads)
  return w

def Alternatives (f : Frame) (w : World) :=
  Entered f.heap w ∧ InheritedIn f.heap ∧
  Get getter f.heap globalId objectText global 3 (.normal standard,f.heap) ∧
  contextual false f.heap = some .wrote ∧ contextual true f.heap = some .referenceError ∧
  Resolved f.heap eqReads

theorem alternatives_ok (ok : alternatives f = some w) : Alternatives f w := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,noneOwn,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,write,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,reads,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  have standardOutcome := entered write
  have inherited : InheritedIn f.heap :=
    ⟨⟨o,node,of_decide_eq_true (GeneratorMeta.guarded noneOwn)⟩,standardOutcome.1⟩
  exact ⟨standardOutcome,inherited,inherited_has_binding inherited,contextual_result inherited false,
    contextual_result inherited true,resolved (GeneratorMeta.guarded reads)⟩

/-- Even when the host reports a ReferenceError, the ordinary Set rule
cannot derive an abrupt completion from this same pre-store heap. -/
theorem ordinary_only (paths : Alternatives f w)
    (out : Set getter f.heap globalId objectText standard global 3 result) :
    result = (.normal true,w) :=
  Option.some.inj ((set_iff.mp out).symm.trans (set_iff.mp paths.1.2.2.1))

def branch (wrote : Bool) (p : Program) (xs : List Text) : Option World := do
  let f ← prepare p
  let w ← alternatives f
  finish wrote p xs f.wrapper f.limit f.methods (if wrote then w else f.heap)

def Compared (p : Program) (xs : List Text) :=
  ∃ f w v c, Prepared p f ∧ Alternatives f w ∧
    Finished true p xs f.wrapper f.limit f.methods w v ∧
    Finished false p xs f.wrapper f.limit f.methods f.heap c ∧ v ≠ c

theorem compared (normal : (branch true p xs).isSome = true)
    (caught : (branch false p xs).isSome = true) : Compared p xs := by
  cases a : branch true p xs with
  | none => rw [a] at normal; cases normal
  | some v =>
    cases b : branch false p xs with
    | none => rw [b] at caught; cases caught
    | some c =>
      obtain ⟨f,pre,rest⟩ := Assign.bind_some_iff.mp a
      obtain ⟨w,both,base⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨g,pre₂,other⟩ := Assign.bind_some_iff.mp b
      cases Option.some.inj (pre.symm.trans pre₂)
      obtain ⟨_,_,newResult⟩ := Assign.bind_some_iff.mp other
      have stdRun : Finished true p xs f.wrapper f.limit f.methods w v := finished base
      have diagRun : Finished false p xs f.wrapper f.limit f.methods f.heap c := finished newResult
      refine ⟨f,w,v,c,prepared pre,alternatives_ok both,stdRun,diagRun,?_⟩
      obtain ⟨_,_,_,_,_,_,_,_,_,yes⟩ := stdRun
      obtain ⟨_,_,_,_,_,_,_,_,_,no⟩ := diagRun
      exact distinguished yes no

def Both (strict : Bool) (effective : String) (xs : List Text) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p ∧ Compared p xs

theorem both_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool} {xs : List Text}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (written : (branch true program xs).isSome = true)
    (caught : (branch false program xs).isSome = true) :
    Both strict (script strict src) xs :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok,compared written caught⟩

end JsProof.Test262.StringBoundSplit
