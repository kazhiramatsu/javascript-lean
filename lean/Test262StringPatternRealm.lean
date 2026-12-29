import Test262RegExpMatchesRead
import Test262StringScripts

/-! A fresh projection of the String and RegExp intrinsics. Primitive
receivers start property search on the String prototype with the
original primitive as Receiver. Boxed strings keep their internal
value and use the prototype's ordinary toString during conversion.
No access to string index descriptors is admitted here. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.StringPattern
open Objects
open Values (Text Datum)
open StringScripts (State World proto getter)
open RegExpMatch (Lookup)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)

inductive Method where
  | search | matching
  deriving Lean.ToExpr, DecidableEq

def Method.kind : Method → RegExpProtocol.Kind
  | .search => .search
  | .matching => .matches

def Method.name : Method → String
  | .search => "search"
  | .matching => "match"

def ctor := RegExpProtocol.initial.nodes.length
def Method.owner : Method → ObjectId
  | .search => ctor + 1
  | .matching => ctor + 2

def stringProto : ObjectId := 13

def owner := proto functionPrototype
  [(key "prototype",.data (.object stringProto) false false false)]

def initial : World :=
  let h := RegExpProtocol.initial
  let root := ((h.node globalId).getD {}).put (key "String") (BoxedBrand.link ctor)
  let s := (h.node stringProto).getD {}
  let installed := (s.put (key "search") (BoxedBrand.link Method.search.owner)).put
    (key "match") (BoxedBrand.link Method.matching.owner)
  let t := (h.setNode globalId root).setNode stringProto installed
  {t with nodes := t.nodes ++ [owner,proto functionPrototype,proto functionPrototype]}

def stringBinding : Lookup := ⟨globalId,key "String",.object ctor⟩

def constructor : List Lookup :=
  [stringBinding,⟨ctor,key "prototype",.object stringProto⟩]

def Method.lookup (m : Method) (h : World) (v : Objects.Value) :=
  let o := match v with
    | .object i => some i
    | .primitive (.text _) => some stringProto
    | _ => none
  o.bind fun i => get getter h i (key m.name) v 3

def Selected (m : Method) (h : World) (v : Objects.Value) (t : World) : Prop :=
  ∃ i, (v = .object i ∨ (∃ s, v = .primitive (.text s) ∧ i = stringProto)) ∧
    Get getter h i (key m.name) v 3 (.normal (.object m.owner),t)

theorem selected {m : Method} (ok : m.lookup h v = some (.normal (.object m.owner),t)) :
    Selected m h v t := by
  cases v with
  | object i => exact ⟨i,.inl rfl,get_iff.mpr ok⟩
  | symbol => cases ok
  | primitive d =>
    cases d <;> first | cases ok | exact ⟨_,.inr ⟨_,rfl,rfl⟩,get_iff.mpr ok⟩

theorem Selected.coercible (ok : Selected m h v t) : Strings.nullish v = false := by
  obtain ⟨_,eq,_⟩ := ok
  rcases eq with rfl|⟨_,rfl,_⟩ <;> rfl

inductive Subject where
  | literal | stringCall | boxed
  deriving Lean.ToExpr, DecidableEq

def charRange (s : Text) := s.all fun c => decide (32 ≤ c ∧ c < 127)

def make (s : Text) : Subject → Option (Objects.Value × World)
  | .literal => some (.primitive (.text s),initial)
  | .stringCall => do
    guard (RegExpMatch.resolve initial [stringBinding])
    let (.normal t,h) ← Strings.toText StringScripts.operations initial (.primitive (.text s)) | none
    return (.primitive (.text t),h)
  | .boxed => do
    guard (RegExpMatch.resolve initial constructor)
    let (.normal t,h) ← Strings.toText StringScripts.operations initial (.primitive (.text s)) | none
    StringScripts.simple (.boxed (.datum (.text t))) h

def Converted (h : World) (v : Objects.Value) (s : Text) (t : World) :=
  Strings.Coerced StringScripts.operations h v .string StringScripts.codec.asText (.normal s,t)

inductive Made (s : Text) : Subject → Objects.Value → World → Prop where
  | literal : Made s .literal (.primitive (.text s)) initial
  | called : RegExpMatch.Resolved initial [stringBinding] →
      Converted initial (.primitive (.text s)) t h → Made s .stringCall (.primitive (.text t)) h
  | constructed : RegExpMatch.Resolved initial constructor →
      Converted initial (.primitive (.text s)) t h →
      StringScripts.simple (.boxed (.datum (.text t))) h = some (v,u) → Made s .boxed v u

theorem made (ok : make s mode = some (v,t)) : Made s mode v t := by
  cases mode with
  | literal => cases ok;exact .literal
  | stringCall =>
    rw [make] at ok
    obtain ⟨_,ready,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,h⟩,step,rest⟩ := Assign.bind_some_iff.mp rest
    cases c <;> cases rest
    exact .called (RegExpMatch.resolved (GeneratorMeta.guarded ready)) (Strings.coerce_iff.mp step)
  | boxed =>
    rw [make] at ok
    obtain ⟨_,ready,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,h⟩,step,rest⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | normal t =>
      exact .constructed (RegExpMatch.resolved (GeneratorMeta.guarded ready))
        (Strings.coerce_iff.mp step) rest
    | _ => cases rest

theorem installed (m : Method) (s : Text) :
    RegExpMatch.Resolved initial constructor ∧ Selected m initial (.primitive (.text s)) initial := by
  cases m <;> exact ⟨RegExpMatch.resolved rfl,selected rfl⟩

end JsProof.Test262.StringPattern
