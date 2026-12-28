import Test262RegExpReplacementCall

/-! A missing replacement method can force search-side conversion.
The own undefined value is installed through ToPropertyDescriptor
and Object.defineProperty, shadowing the inherited symbol method.
The first assertion distinguishes the two renderers. Subsequent
assertions are executed only on the path that reached them. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpReplacementRendering
open Objects
open Values (Text)
open StringFlags (replacementKey)
open StringScripts (World State getter proto)
open RegExpDisplay (Render)
open RegExpRecompile (Machine)
open RegExpMatch (resolve resolved Resolved)
open RegExpTemplate (text)
open Objects.Properties (Hooks defineProperty)
open PrimitiveHome (key)

def descriptor := proto 0 [(key "value",.fresh .undef)]
def hooks : Hooks State := ⟨getter,fun _ _ => false⟩

def hidden (h : World) (i : ObjectId) :=
  (h.node i).bind (fun o => o.own replacementKey) = some (.data .undef false false false)

instance (h : World) (i : ObjectId) : Decidable (hidden h i) := inferInstanceAs (Decidable (_ = _))

def shadow (m : Machine) (i : ObjectId) : Option Machine := do
  if resolve m.heap definePath then
    let (j,h) := m.heap.allocate descriptor
    let (.normal (.object result),t) ←
      defineProperty .object hooks h 3 (.object i) replacementKey (.object j) | none
    if result = i ∧ hidden t i then return {m with heap := t}
  none

structure Shadowed (m : Machine) (i : ObjectId) (t : Machine) : Prop where
  methods : Resolved m.heap definePath
  definition : ∃ j h, m.heap.allocate descriptor = (j,h) ∧ m.heap.node j = none ∧
    defineProperty .object hooks h 3 (.object i) replacementKey (.object j) =
      some (.normal (.object i),t.heap)
  shape : hidden t.heap i
  intact : t.slots = m.slots

theorem shadowed (ok : shadow m i = some t) : Shadowed m i t := by
  unfold shadow at ok
  split at ok
  next methods =>
    dsimp only at ok
    obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next =>
      split at tail
      next valid =>
        obtain ⟨eq,own⟩ := valid
        cases eq
        cases tail
        exact ⟨resolved methods,⟨_,_,rfl,m.heap.allocate_fresh descriptor,hit⟩,own,rfl⟩
      next => cases tail
    next => cases tail
  next => cases ok

theorem descriptor_effect (ok : Shadowed m i t) :
    ∃ j h fields v before after, m.heap.allocate descriptor = (j,h) ∧
      Objects.Properties.toDescriptor hooks h 3 (.object j) = some (.normal fields,v) ∧
      fields.valid = true ∧ v.node i = some before ∧
      Objects.Properties.Applied before replacementKey fields after ∧ t.heap.node i = some after := by
  obtain ⟨j,h,alloc,_,hit⟩ := ok.definition
  obtain ⟨_,_,_,_,read,valid,node,change,done,_⟩ := Objects.Properties.successful_definition hit
  exact ⟨j,h,_,_,_,_,alloc,read,valid,node,change,done⟩

structure Row where
  pattern : RegExpSetSite.Literal
  subject : Text
  replacement : Text
  expected : Text
  message : Text
  deriving Lean.ToExpr

def reveal (m : Machine) (r : Row) : Option (ObjectId × Machine) := do
  if Strings.allowed r.message then
    let (i,t) ← create m r.pattern
    return (i,← shadow t i)
  else none

def Revealed (m : Machine) (r : Row) (i : ObjectId) (t : Machine) :=
  Strings.allowed r.message = true ∧ ∃ u, Created m r.pattern i u ∧ Shadowed u i t

theorem revealed (ok : reveal m r = some (i,t)) : Revealed m r i t := by
  unfold reveal at ok
  split at ok
  next valid =>
    obtain ⟨⟨_,_⟩,built,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,hit,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    exact ⟨valid,_,created built,shadowed hit⟩
  next => cases ok

def search (render : Render) (m : Machine) (r : Row) (i : ObjectId) :=
  invoke render m none i true r.subject (.object i) (text r.replacement)

def Searched (render : Render) (m : Machine) (r : Row) (i : ObjectId) :=
  Called render m none i true r.subject (.object i) (text r.replacement)

def checks : List Row → Machine → Option Machine
  | [],m => some m
  | r :: rs,m => do
    let (i,h) ← reveal m r
    let (s,t) ← search compact h r i
    if s = r.expected then checks rs t else none

inductive Checks : List Row → Machine → Machine → Prop where
  | nil : Checks [] h h
  | cons : Revealed m r i h → Searched compact h r i r.expected t → Checks rs t u →
      Checks (r :: rs) m u

theorem checked (ok : checks rs m = some t) : Checks rs m t := by
  induction rs generalizing m with
  | nil => cases ok;exact .nil
  | cons r rs ih =>
    rw [checks] at ok
    obtain ⟨⟨_,_⟩,found,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,sent,tail⟩ := Assign.bind_some_iff.mp rest
    dsimp only at tail
    split at tail
    next same => cases same;exact .cons (revealed found) (called sent) (ih tail)
    next => cases tail

def contrast (r : Row) (rs : List Row) : Option Machine := do
  let (i,h) ← reveal initial r
  let (s,t) ← search compact h r i
  let (different,_) ← search grouped h r i
  if s = r.expected ∧ different ≠ r.expected then checks rs t else none

def Contrast (r : Row) (rs : List Row) (u : Machine) :=
  ∃ i h t different v, Revealed initial r i h ∧ Searched compact h r i r.expected t ∧
    Searched grouped h r i different v ∧ different ≠ r.expected ∧ Checks rs t u

theorem contrasted (ok : contrast r rs = some u) : Contrast r rs u := by
  obtain ⟨⟨_,_⟩,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,direct,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨_,_⟩,alt,tail⟩ := Assign.bind_some_iff.mp rest
  dsimp only at tail
  split at tail
  next good =>
    obtain ⟨eq,ne⟩ := good
    cases eq
    exact ⟨_,_,_,_,_,revealed found,called direct,called alt,ne,checked tail⟩
  next => cases tail

end JsProof.Test262.RegExpReplacementRendering
