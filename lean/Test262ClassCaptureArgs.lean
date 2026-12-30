import Test262ClassCaptureArgsRead
import Test262Source

/-!
The input controls role, call argument and expected literals. Each call has its own activation. Only the methods version does prototype dispatch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassCaptureArgs
open JsProof.Objects
open JsProof.Values (Text)
open GeneratorMeta (V key num flag ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)


def append (method : Bool) (a : Invocation) (log : Methods.Log) :=
  if method then Methods.push log a.role a.supplied
  else log ++ [⟨Methods.fn a.role,.undef,args a.supplied⟩]

def dispatch (method : Bool) (a : Invocation) (log : Methods.Log) : Prop :=
  if method then Methods.Dispatch a.role a.supplied log (append true a log)
  else a.role ≠ .getter ∧ a.role ≠ .setter ∧
    append false a log = log ++ [⟨Methods.fn a.role,.undef,args a.supplied⟩]

def completed (method : Bool) : List Invocation → Methods.Log → Methods.Log
  | [],log => log
  | a::as',log => completed method as' (append method a log)

inductive Invoked (method : Bool) : List Invocation → Methods.Log → Prop where
  | nil : Invoked method [] log
  | cons : dispatch method a log → Checked a →
      Invoked method tail (append method a log) → Invoked method (a::tail) log

def regularOnly (k : Role) := k ≠ .getter ∧ k ≠ .setter

theorem executed {method : Bool} {calls : List Invocation} (log : Methods.Log)
    (scope : ∀ r, method = false → r ∈ calls.map Invocation.role → regularOnly r)
    (ok : calls.all allowed = true) :
    Invoked method calls log := by
  induction calls generalizing log with
  | nil => exact .nil
  | cons a tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have seen := checked.mp ok.1
    refine .cons ?_ seen (ih _ (fun r f k => scope r f (.tail _ k)) ok.2)
    cases method with
    | true => exact Methods.dispatched seen.ran.1 _
    | false => exact ⟨(scope _ rfl (.head _)).1,(scope _ rfl (.head _)).2,rfl⟩

theorem Invoked.all {method calls log} (go : Invoked method calls log) :
    calls.all allowed = true := by
  induction go with
  | nil => rfl
  | cons _ seen _ ih =>
    rw [List.all_cons,Bool.and_eq_true]
    exact ⟨checked.mpr seen,ih⟩

theorem exact_count {method calls log} (go : Invoked method calls log) :
    (completed method calls log).length = log.length + calls.length := by
  induction go with
  | nil => rfl
  | @cons a log tail _ _ _ ih =>
    rw [completed,ih,List.length_cons,Nat.add_succ,← Nat.succ_add]
    have one : (append method a log).length = log.length + 1 := by
      unfold append
      split
      · exact List.length_append
      · exact List.length_append
    rw [one]

theorem distinct (method : Bool) : (required method).Nodup := by cases method <;> decide

def approved (p : Program) :=
  decide (p.calls.map Invocation.role = required p.methods) && p.calls.all allowed

structure Effects (p : Program) : Prop where
  shape : p.calls.map Invocation.role = required p.methods
  objects : (p.calls.map Invocation.role).Nodup
  prepared : p.methods = true →
    FunctionNew.Base.Constructed Methods.invoke Methods.blankBody 0 3 1 Methods.initial
      (.normal (.object 9),Methods.instanceHeap []) ∧
    Methods.prototype.own Methods.slot = some (.accessor (some 5) (some 6) false true)
  calls : Invoked p.methods p.calls []
  count : (completed p.methods p.calls []).length = p.calls.length

theorem approved_iff {p} : approved p = true ↔ Effects p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨same,checks⟩
    have ordinary : ∀ r, p.methods = false → r ∈ p.calls.map Invocation.role → regularOnly r := by
      intro r no here
      rw [same,no,required] at here
      cases here with
      | head => unfold regularOnly; decide
      | tail _ here =>
        cases here with
        | head => unfold regularOnly; decide
        | tail _ here =>
          cases here with
          | head => unfold regularOnly; decide
          | tail _ h => cases h
    have run := executed [] ordinary checks
    refine ⟨same,?_,fun _ => ⟨Methods.constructed,Methods.merged.2.2⟩,run,?_⟩
    · rw [same];exact distinct _
    · rw [exact_count run,List.length_nil,Nat.zero_add]
  · intro observed
    exact ⟨observed.shape,observed.calls.all⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lex strict effective ts ∧ parse ts = some p ∧ Effects p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨_,_,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,scan,source,e⟩ := ok
  exact ⟨ts,p,scan,source,approved_iff.mpr e⟩

end JsProof.Test262.ClassCaptureArgs
