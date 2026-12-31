import ObjectTemporalDurationOrderRule
import Test262TemporalRelativeType

/-!
The executable checker maps local names to duration values. The semantics keeps the separate object identities produced at each declaration, even when two ten-field records coincide. A successful program ends in an assertion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeReject (Action Method)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration Context)
open TemporalRound (Held Created)
open DurationOrder (resolve Computes)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {a b d : Duration} {x : String}

def realmKey : Action := ⟨.compare,[],.string⟩

inductive Expect where
  | range
  | test (same : Bool) (n : Int)
  deriving Lean.ToExpr

structure Call where
  left : String
  right : String
  supplied : Bool
  goal : Expect
  deriving Lean.ToExpr

inductive Line where
  | decl (id : String) (arg : Input)
  | assert (call : Call)
  deriving Lean.ToExpr

structure Program where
  body : List Line
  deriving Lean.ToExpr

abbrev Names (α : Type) := List (String × α)

def find {α : Type} (x : String) : Names α → Option α
  | [] => none
  | (y,a)::xs => if x = y then some a else find x xs

def matchesResult : Expect → DurationOrder.Result → Bool
  | .range,.missing => true
  | .test same n,.number k => decide ((Number.ofInt k).sameValue (.ofInt n) = same)
  | _,_ => false

def accepts (table : Names Duration) (c : Call) : Bool :=
  (find c.left table).any fun a => (find c.right table).any fun b =>
    matchesResult c.goal (resolve a b)

def steps (table : Names Duration) : List Line → Bool
  | [] => false
  | .decl id arg :: rest =>
    (find id table).isNone && (duration arg).any (fun d => steps ((id,d)::table) rest)
  | .assert c :: rest => accepts table c && (rest.isEmpty || steps table rest)

def check (p : Program) := steps [] p.body

structure Agrees (r : Realm) (w : World S) (table : Names Duration) (env : Names ObjectId) : Prop where
  empty : ∀ x, find x table = none → find x env = none
  hit : ∀ x d, find x table = some d → ∃ i, find x env = some i ∧ Held r w (point d) i ∧
    d.valid = true

variable {table : Names Duration} {env : Names ObjectId}

theorem start (r : Realm) (w : World S) : Agrees r w [] [] :=
  ⟨fun _ _ => rfl,fun _ _ no => by cases no⟩

theorem Agrees.keep (h : Agrees r w table env) (ext : w.extendsHeap z) : Agrees r z table env := by
  refine ⟨h.empty,?_⟩
  intro y d eq
  obtain ⟨i,var,held,valid⟩ := h.hit _ _ eq
  exact ⟨_,var,held.more ext,valid⟩

theorem Agrees.bind (h : Agrees r w table env) (x : String) (held : Held r w (point d) i)
    (valid : d.valid = true) : Agrees r w ((x,d)::table) ((x,i)::env) := by
  constructor
  · intro y absent
    rw [find] at absent ⊢
    split at absent
    · cases absent
    · exact (ite_eq_right (by assumption)).trans (h.empty y absent)
  · intro y p found
    rw [find] at found
    split at found
    · next eq =>
      cases found
      exact ⟨i,by rw [find,ite_eq_left eq],held,valid⟩
    · next ne =>
      obtain ⟨k,hit,ready,ok⟩ := h.hit _ _ found
      exact ⟨_,by rw [find,ite_eq_right ne,hit],ready,ok⟩

end JsProof.Test262.TemporalDurationOrder
