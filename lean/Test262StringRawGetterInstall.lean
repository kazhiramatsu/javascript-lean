import Test262StringRawGetterFocus

/-! Select Object.defineProperty and evaluate its actual arguments.
ToPropertyDescriptor inspects the get method as a data property of
the newly allocated attributes object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.StringRawGetter
open Objects
open PrimitiveHome (key)
open StringScripts (World getter proto)
open StringRegExp (hooks attributes)

def initial : World :=
  let global := proto 0 [GeneratorMeta.hidden "String" (.object 35) true,
    GeneratorMeta.hidden "Symbol" (.object 39) true, GeneratorMeta.hidden "Object" (.object 41) true]
  let h := JsProof.Test262.StringRaw.initial.setNode 34 global
  {h with nodes := h.nodes ++ [
    GeneratorMeta.fn 38 "Object" 1
      [GeneratorMeta.hidden "defineProperty" (.object 42) true, GeneratorMeta.link 0 false],
    GeneratorMeta.fn 38 "defineProperty" 3]}

def target (h : World) (name : String) (site : Site) : Option (ObjectId × World) := do
  let .object root ← h.extra.read name | none
  match site with
  | .raw => return (root,h)
  | _ => nested h root

inductive Target (h : World) (name : String) : Site → ObjectId → World → Prop where
  | root : h.extra.read name = some (.object i) → Target h name .raw i h
  | inner : h.extra.read name = some (.object root) → site ≠ .raw →
    Get getter h root Objects.StringRaw.rawKey (.object root) h.nodes.length (.normal (.object i),t) →
    Target h name site i t

theorem targeted (ok : target h name site = some (i,t)) : Target h name site i t := by
  obtain ⟨v,hit,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object root =>
    cases site with
    | raw => cases rest; exact .root hit
    | length | index =>
      exact .inner hit (by intro no;cases no)
        (JsProof.Test262.StringRaw.read_iff.mp (nested_read rest))
  | _ => cases rest

def descriptor (h : World) (change : Bool) :=
  let (attr,t) := attributes h .throwing
  let o := (t.node attr).getD {}
  let u := if change then t.setNode attr (o.put (key "configurable") (.fresh (.primitive (.flag true))))
    else t
  (attr,u)

def Site.text (site : Site) :=
  match site.key with | .string k => k | .symbol _ => []

theorem keyed (site : Site) (h : World) :
    OwnCheck.Probe.Keyed StringCalls.ops.conversion StringCalls.ops.toPrimitive
      h (.primitive (.text site.text)) (.normal site.key,h) := by
  cases site <;> exact OwnCheck.Probe.toKey_iff.mp rfl

structure Ready where
  owner : ObjectId
  fn : ObjectId
  heap : World
  prior : Option Descriptor

def install (h : World) (name : String) (s : Slot) : Option Ready := do
  let a ← StringCodes.ref h 34 (key "Object") 41
  let b ← StringCodes.ref a 41 (key "defineProperty") 42
  let (i,t) ← target b name s.site
  let (attr,u) := descriptor t s.configurable
  let (.normal (.object j),w) ← Objects.Properties.defineProperty .object hooks u 3
    (.object i) s.site.key (.object attr) | none
  if j = i then return ⟨i,t.nodes.length+1,w,(t.node i).bind fun o => o.own s.site.key⟩ else none

def Defined (h : World) (name : String) (s : Slot) (r : Ready) :=
  ∃ a b t,
    Get getter h 34 (key "Object") (.object 34) 3 (.normal (.object 41),a) ∧
    Get getter a 41 (key "defineProperty") (.object 41) 3 (.normal (.object 42),b) ∧
    Target b name s.site r.owner t ∧
    r.fn = t.nodes.length+1 ∧
    r.prior = (t.node r.owner).bind (fun o => o.own s.site.key) ∧
    let attrs := descriptor t s.configurable
    OwnCheck.Probe.Keyed StringCalls.ops.conversion StringCalls.ops.toPrimitive
        attrs.2 (.primitive (.text s.site.text)) (.normal s.site.key,attrs.2) ∧
    ∃ d u before after, Objects.Properties.toDescriptor hooks attrs.2 3 (.object attrs.1) =
        some (.normal d,u) ∧ d.valid = true ∧ u.node r.owner = some before ∧
      Objects.Properties.Applied before s.site.key d after ∧ r.heap.node r.owner = some after ∧
      r.heap = u.setNode r.owner after

theorem defined (ok : install h name s = some r) : Defined h name s r := by
  obtain ⟨a,base,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,method,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨i,t⟩,arg,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨c,u⟩,applied,rest⟩ := Assign.bind_some_iff.mp rest
  cases c with
  | normal v =>
    cases v with
    | object j =>
      dsimp only at rest
      split at rest
      next same =>
        subst j
        cases rest
        exact ⟨a,b,t,StringCodes.referenced base,StringCodes.referenced method,targeted arg,
          rfl,rfl,keyed _ _,Objects.Properties.successful_definition applied⟩
      next => cases rest
    | _ => cases rest
  | _ => cases rest

end JsProof.Test262.StringRawGetter
