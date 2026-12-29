import Test262JSONReviver
import Test262JSONMember
import Test262OwnCheckRules

/-! Observations after the final root call. These scripts only ask
for own data and the ordinary hasOwnProperty method on an object
with no shadowing property of that name. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONInspection
open Objects
open GeneratorMeta (V)
open Values (Text checked_all)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

inductive Query where
  | own (key : Text)
  | read (key : Key) (literal : JSONDirect.Literal)
  deriving Repr, Lean.ToExpr

def holds (o : Object) : Query → Bool
  | .own k =>
    (o.own (GeneratorMeta.key "hasOwnProperty")).isNone &&
      OwnCheck.Probe.answer .hasOwnProperty (o.own (.string k))
  | .read k lit =>
    match o.own k with
    | some (.data v ..) => lit.eval.any fun d => decide (v = .primitive d)
    | _ => false

variable {S : Type}

inductive Answer (s : Heap S) (i : ObjectId) : Query → Prop where
  | own (node : s.node i = some o) (clear : o.own (GeneratorMeta.key "hasOwnProperty") = none)
      (test : OwnCheck.Probe.Inspected (fun _ _ => true) .hasOwnProperty i (.string k) s
        (.normal (GeneratorMeta.flag true),s)) : Answer s i (.own k)
  | read (literal : lit.eval = some d)
      (access : ∀ getter, Get getter s i k (.object i) 1 (.normal (.primitive d),s)) :
      Answer s i (.read k lit)

theorem answered {s : Heap S} {i o ask} (node : s.node i = some o)
    (ok : holds o ask = true) : Answer s i ask := by
  cases ask with
  | own k =>
    obtain ⟨clear,accept⟩ := Bool.and_eq_true_iff.mp ok
    refine .own node (Option.isNone_iff_eq_none.mp clear) ⟨rfl,o,node,?_⟩
    rw [accept]
  | read k lit =>
    rw [holds] at ok
    cases slot : o.own k with
    | none => rw [slot] at ok; cases ok
    | some desc =>
      rw [slot] at ok
      cases desc with
      | accessor => cases ok
      | data v w e c =>
        dsimp only at ok
        cases litEq : lit.eval with
        | none => rw [litEq] at ok; cases ok
        | some d =>
          rw [litEq] at ok
          have eq : v = .primitive d := of_decide_eq_true ok
          rw [eq] at slot
          exact .read litEq (fun _ => ⟨_,.own node slot,.data⟩)

def observed (s : Heap S) (i : ObjectId) (queries : List Query) : Bool :=
  (s.node i).any fun o => queries.all (holds o)

theorem observations {s : Heap S} {i queries} (ok : observed s i queries = true) :
    ∀ q ∈ queries, Answer s i q := by
  unfold observed at ok
  cases node : s.node i with
  | none => rw [node] at ok; cases ok
  | some o =>
    rw [node] at ok
    exact fun q mem => answered node ((checked_all _ _).mp ok q mem)

def query (result : String) : Reader Query
  | .word "assert" :: .lp :: .word name :: ts => do
    guard (name = result)
    let .str k :: .rp :: rest ← consume [.dot,.word "hasOwnProperty",.lp] ts | none
    return (.own k,← finish rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: ts => do
    guard (name = result)
    let (field,.comma :: rest) ← JSONMember.field ts | none
    let (v,rest) ← JSONDirect.literal rest
    return (.read field v,← finish rest)
  | _ => none

def queries (result : String) : Nat → Input → Option (List Query)
  | 0,_ => none
  | _+1,[] => some []
  | fuel+1,ts => do
    let (q,rest) ← query result ts
    return q :: (← queries result fuel rest)

/-- Keep binding names until all dependent references have been checked. -/
structure Params where
  body : Text
  result : String
  key : String
  value : String

def params : Reader Params
  | .word "var" :: .word source :: .eq :: .str text :: .semi ::
      .word "var" :: .word result :: .eq :: ts => do
    let ts ← consume [.word "JSON",.dot,.word "parse",.lp,.word source,.comma,
      .word "function",.lp] ts
    let .word k :: .comma :: .word v :: .rp :: .lc :: rest := ts | none
    guard (BoundInvocation.distinct [source,result,k,v])
    return (⟨text,result,k,v⟩,rest)
  | _ => none

def condition (key : String) : Reader Text
  | .word "if" :: .lp :: .word name :: .same :: .str k :: .rp :: ts => do
    guard (name = key)
    return (k,ts)
  | _ => none

def complete (p : Params) (ts : Input) : Option Input :=
  consume [.word "return",.word p.value,.semi,.rc,.rp,.semi] ts

end JsProof.Test262.JSONInspection
