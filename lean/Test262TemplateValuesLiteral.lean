import Test262TemplateValuesMap

/-!
A tagged template contributes one more literal segment than it has
substitutions. Substitution arguments are passed without string conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateValues
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (protect protect_holds Holds)

structure Literal (A : Type) where
  first : Segment
  rest : List (A × Segment)
  deriving Lean.ToExpr, Repr

def Literal.parts (l : Literal A) := l.first :: l.rest.map Prod.snd
def Literal.arguments (l : Literal A) := l.rest.map Prod.fst

theorem Literal.size (l : Literal A) : l.parts.length = l.arguments.length+1 := by
  rw [Literal.parts,Literal.arguments,List.length_cons,List.length_map,List.length_map]

namespace Read

def remaining (expression : Reader A) : Nat → Stop → Reader (List (A × Segment))
  | _,.final,t => some ([],t)
  | 0,.hole,_ => none
  | n+1,.hole,t => do
    let (v,t) ← expression t
    let ((s,k),t) ← segment false t
    let (rest,t) ← remaining expression n k t
    pure ((v,s)::rest,t)

def literal (expression : Reader A) : Reader (Literal A) := fun t => do
  let ((s,k),t) ← segment true t
  let (xs,t) ← remaining expression (t.length+1) k t
  pure (⟨s,xs⟩,t)

inductive More (expression : Reader A) : Stop → Tokens → List (A × Segment) → Tokens → Prop where
  | done : More expression .final t [] t
  | next : expression ts = some (v,t) → segment false t = some ((s,k),u) →
      More expression k u rest tail → More expression .hole ts ((v,s)::rest) tail

theorem more_sound {expression : Reader A} {n k ts xs tail}
    (ok : remaining expression n k ts = some (xs,tail)) : More expression k ts xs tail := by
  induction n generalizing k ts xs with
  | zero =>
    cases k with
    | final => cases ok; exact .done
    | hole => cases ok
  | succ n ih =>
    cases k with
    | final => cases ok; exact .done
    | hole =>
      obtain ⟨⟨v,t⟩,one,ok⟩ := unpack ok
      obtain ⟨⟨⟨s,k⟩,u⟩,next,ok⟩ := unpack ok
      obtain ⟨⟨rest,tail⟩,scan,ok⟩ := unpack ok
      cases ok
      exact .next one next (ih scan)

theorem literal_sound {expression : Reader A} {ts l tail}
    (ok : literal expression ts = some (l,tail)) :
    ∃ k t, segment true ts = some ((l.first,k),t) ∧ More expression k t l.rest tail := by
  obtain ⟨⟨⟨s,k⟩,t⟩,one,ok⟩ := unpack ok
  obtain ⟨⟨xs,tail⟩,scan,ok⟩ := unpack ok
  cases ok
  exact ⟨k,t,one,more_sound scan⟩

def atom : Reader V
  | ⟨.str s,_⟩::t => some (.primitive (.text s),t)
  | ⟨.number n,_⟩::t => some (num n,t)
  | _ => none

end Read

inductive Field where
  | cooked (i : Nat)
  | raw (i : Nat)
  | argument
  deriving Repr, Lean.ToExpr

structure Observation where
  field : Field
  expected : V
  deriving Repr, Lean.ToExpr

def Field.eval (l : Literal V) : Field → Option V
  | .cooked i => (Template.atIndex l.parts i).map Segment.value
  | .raw i => (Template.atIndex l.parts i).map Segment.spelling
  | .argument => l.arguments.head?

def Observation.check (l : Literal V) (q : Observation) :=
  decide (q.field.eval l = some q.expected)

structure Tag where
  literal : Literal V
  tests : List Observation
  deriving Repr, Lean.ToExpr

def Tag.check (c : Tag) :=
  decide (c.literal.parts.length ≤ Objects.Arrays.maxLength) &&
    c.tests.all (Observation.check c.literal)

def Tag.Checked (c : Tag) :=
  c.literal.parts.length ≤ Objects.Arrays.maxLength ∧
    ∀ t ∈ c.tests, t.field.eval c.literal = some t.expected

theorem comparisons {l : Literal V} {ts : List Observation} :
    ts.all (Observation.check l) = true ↔
      ∀ t ∈ ts, t.field.eval l = some t.expected := by
  induction ts with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ u mem
      cases mem with
      | head => exact of_decide_eq_true a
      | tail _ rest => exact b _ rest
    · intro all
      exact ⟨decide_eq_true (all t (.head _)),fun _ mem => all _ (.tail _ mem)⟩

theorem Tag.check_iff {t : Tag} : t.check = true ↔ t.Checked := by
  rw [Tag.check,Bool.and_eq_true,comparisons]
  exact ⟨fun ok => ⟨of_decide_eq_true ok.1,ok.2⟩,fun ok => ⟨decide_eq_true ok.1,ok.2⟩⟩

end JsProof.Test262.TemplateValues
