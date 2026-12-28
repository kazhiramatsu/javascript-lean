import Test262ApplyEffectsResults
import ObjectDefineOwn

/-!
Rest parameters and argument lists made from boxed primitives, an
ordinary object or a freshly created zero-parameter function. Replacing
the function's configurable own length differs from creating the first
own length on a wrapper. Only the listed properties are observed.
The descriptor source contains a callable get method and no other fields.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ApplyEffects
open Objects Objects.FunctionDispatch Objects.FunctionDispatch.Effects
open Objects.Assign (lengthKey indexKey)
open Values (Number Text)

def Kind.original : Kind → Objects.Object
  | .function => (plain functionProto).put lengthKey (.data (num 0) false false true)
  | .object => plain objectProto
  | .number => plain numberProto
  | .boolean => plain booleanProto

def descriptor (g : ObjectId) : Properties.Fields := { getter := some (some g) }

def install (k : Kind) (g : ObjectId) := Properties.define k.original lengthKey (descriptor g)

theorem installed (k : Kind) (g : ObjectId) : ∃ o, install k g = some o ∧
    Properties.Applied k.original lengthKey (descriptor g) o ∧
    o.own lengthKey = some (.accessor (some g) none false (decide (k = .function))) := by
  cases k <;> exact ⟨_,rfl,Properties.define_iff.mp rfl,rfl⟩

def closure (h : Store) : ObjectId := h.nodes.length + 1

def before (h : Store) (p : RestCase) (o : Objects.Object) :=
  let (id,s) := h.allocate o
  let (g,t) := s.allocate (plain functionProto)
  let state := {t.extra with constants := (g,p.size)::t.extra.constants}
  (id,{t with extra := state})

theorem fresh_constant (h : Store) (p : RestCase) (o : Objects.Object) :
    captured (closure h) (before h p o).2.extra.constants = some p.size := by
  suffices id : (h.allocate o).2.nodes.length = closure h by
    change captured (closure h) (((h.allocate o).2.nodes.length,p.size) :: h.extra.constants) = _
    rw [id,captured]
    exact ite_eq_left (Nat.beq_refl _)
  change (h.nodes ++ [o]).length = _
  rw [List.length_append]
  rfl

def compare (h : Store) (array : ObjectId) (expected : List V) :=
  decide (provide ops 64 h array = some (.normal expected,h))

def single (strict : Bool) (h : Store) (p : RestCase) : Option Store := do
  let o ← install p.source (closure h)
  let (id,s) := before h p o
  let (.normal (.object result),t) ← runList .reflect strict .rest s (.primitive .null) (.object id)
    | none
  guard (compare t result p.expected)
  return t

def Restored (strict : Bool) (h : Store) (p : RestCase) (t : Store) :=
  ∃ o, Properties.Applied p.source.original lengthKey (descriptor (closure h)) o ∧
    let (id,s) := before h p o
    ∃ result,
      Returned strict .rest s (.primitive .null) id 64 (.object result) t ∧
      Collected ops t result 64 p.expected t

theorem restored {strict h p t} (ok : single strict h p = some t) :
    Restored strict h p t := by
  obtain ⟨o,made,more⟩ := Assign.bind_some_iff.mp ok
  refine ⟨o,Properties.define_iff.mp made,?_⟩
  cases prep : before h p o with
  | mk id s =>
    rw [prep] at more
    dsimp only at more ⊢
    obtain ⟨⟨tag,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp more
    cases tag with
    | normal v =>
      cases v with
      | object result =>
        obtain ⟨_,yes,eq⟩ := Assign.bind_some_iff.mp rest
        cases eq
        have tested : compare t result p.expected = true := by
          cases choice : compare t result p.expected with
          | false => simp [guard,choice] at yes
          | true => rfl
        exact ⟨result,returned.mp hit,collected_iff.mp (of_decide_eq_true tested)⟩
      | _ => cases rest
    | _ => cases rest

def calls (strict : Bool) (h : Store) : List RestCase → Option Store
  | [] => some h
  | p::ps => do calls strict (← single strict h p) ps

inductive AllRestored (strict : Bool) : Store → List RestCase → Store → Prop where
  | done : AllRestored strict h [] h
  | next : Restored strict h p s → AllRestored strict s ps t → AllRestored strict h (p::ps) t

theorem calls_trace {strict h ps t} (ok : calls strict h ps = some t) :
    AllRestored strict h ps t := by
  induction ps generalizing h with
  | nil => cases ok; exact .done
  | cons p ps ih =>
    obtain ⟨s,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (restored first) (ih rest)

end JsProof.Test262.ApplyEffects
