import Test262StringHookBody

/-! Install the indicated own symbol by ordinary assignment or by
Object.defineProperty with the descriptor's sole get field. Check
the resulting descriptor and the distinct IsRegExp lookup separately. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringHook
open Objects
open StringScripts (State World getter proto)

def property (m : Strings.Protocol.Method) := Key.symbol (StringEdition.symbol m.hook)

def secondary : Body → Object
  | .getter => proto 0 [(PrimitiveHome.key "get",.fresh closure)]
  | _ => proto 0

def start (b : Body) : World :=
  let h := StringScripts.initial
  {h with nodes := h.nodes ++ [proto 0,secondary b,{}]}

def Body.accessor : Body → Bool
  | .getter => true
  | _ => false

def Body.descriptor (b : Body) :=
  if b.accessor then Descriptor.accessor (some 25) none false false else Descriptor.fresh closure

def hooks : Objects.Properties.Hooks State := ⟨getter,fun _ i => decide (i = 25)⟩

def install (p : Program) : Option World := do
  let k := property p.method
  let h := start p.body
  if p.body.accessor then
    let (.normal (.object 23),t) ←
      Objects.Properties.defineProperty .object hooks h 3 target k (.object 24) | none
    return t
  else
    let (.normal true,t) ← Objects.set getter h 23 k closure target 3 | none
    return t

def Installed (p : Program) (t : World) :=
  let k := property p.method
  let h := start p.body
  if p.body.accessor then
    ∃ d u before after, Objects.Properties.toDescriptor hooks h 3 (.object 24) = some (.normal d,u) ∧
      d.valid = true ∧ u.node 23 = some before ∧ Objects.Properties.Applied before k d after ∧
      t.node 23 = some after ∧ t = u.setNode 23 after
  else Objects.Set getter h 23 k closure target 3 (.normal true,t)

theorem installed (ok : install p = some t) : Installed p t := by
  dsimp only [install] at ok
  dsimp only [Installed]
  split at ok
  next yes =>
    rw [ite_eq_left yes]
    obtain ⟨out,define,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next =>
      cases rest
      exact Objects.Properties.successful_definition (hooks:=hooks) (h:=start p.body)
        (fuel:=3) (v:=.object 24) (k:=property p.method) define
    next => cases rest
  next no =>
    rw [ite_eq_right no]
    obtain ⟨out,write,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next => cases rest;exact set_iff.mpr write
    next => cases rest

def available (p : Program) (h : World) :=
  if p.method.global then decide (Objects.search h 23 StringScripts.matchKey 3 = some none)
  else true

def prepare (p : Program) : Option World := do
  let h ← install p
  let o ← h.node 23
  if o.own (property p.method) = some p.body.descriptor ∧
      h.extra.count "call" = 0 ∧ available p h then return h
  else none

def Own (p : Program) (h : World) :=
  ∃ o, h.node 23 = some o ∧ o.own (property p.method) = some p.body.descriptor

def Ready (p : Program) (h : World) :=
  Installed p h ∧ Own p h ∧ h.extra.count "call" = 0 ∧
    (p.method.global = true → Search h 23 StringScripts.matchKey 3 none)

theorem prepared (ok : prepare p = some h) : Ready p h := by
  obtain ⟨t,built,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,hit,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next yes =>
    cases rest
    obtain ⟨desc,zero,room⟩ := yes
    refine ⟨installed built,⟨o,hit,desc⟩,zero,?_⟩
    intro global
    rw [available,global] at room
    exact search_iff.mpr (of_decide_eq_true room)
  next => cases rest

end JsProof.Test262.StringHook
