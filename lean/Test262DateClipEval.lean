import Test262DateClipRead

/-!
An overflow must begin on a valid date and store NaN. This rules out
both a preexisting invalid date and an early return with no write.
Each action proves the value available from getTime before the write,
including when the test only checks the first receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateClip
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open GeneratorMeta (unpack guarded)
open DateExpr (Evaluated)
open DateTable (Table Wrote Read)
open DateRealm (Holds)
open DateStatic (Ready)
open DateSetter (Birth New fresh)

def args (env : DateExpr.Env) : List DateExpr.Expr → Option (List Epoch)
  | [] => some []
  | e::es => do
    let n ← e.eval env
    return .finite n :: (← args env es)

inductive Arguments (env : DateExpr.Env) : List DateExpr.Expr → List Epoch → Prop where
  | done : Arguments env [] []
  | more : Evaluated env e n → Arguments env es ns → Arguments env (e::es) (.finite n::ns)

theorem arguments {env es ns} (ok : args env es = some ns) : Arguments env es ns := by
  induction es generalizing ns with
  | nil => cases ok; exact .done
  | cons e es ih =>
    rw [args] at ok
    obtain ⟨n,read,ok⟩ := unpack ok
    obtain ⟨xs,rest,ok⟩ := unpack ok
    cases ok
    exact .more (DateExpr.evaluated read) (ih rest)

def trial (env : DateExpr.Env) (q : Row) : Option Unit := do
  let n ← q.start.eval env
  guard (decide (Birth.eval (.direct (.millis n)) = some (.finite n)))
  let ns ← args env q.args
  guard (decide (numericEdit q.method (.finite n) ns = some (.store .invalid)))

def Action (env : DateExpr.Env) (r : Table) (fn : ObjectId)
    (w : World S) (q : Row) (t : World S) : Prop :=
  ∃ n i a ns, Evaluated env q.start n ∧
    New r fn w (.direct (.millis n)) i (.finite n) a ∧
    Read r a i .getTime (.finite n) (.finite n) ∧ Arguments env q.args ns ∧
    Wrote r q.method a i ns .invalid t ∧ Holds r.realm t i .invalid

theorem action {S} {r : Table} {fn : ObjectId} {w : World S} {env q}
    (pre : Ready r fn w) (ok : trial env q = some ()) :
    ∃ t, Action env r fn w q t ∧ Ready r fn t := by
  rw [trial] at ok
  obtain ⟨n,first,ok⟩ := unpack ok
  obtain ⟨_,finite,ok⟩ := unpack ok
  obtain ⟨ns,inputs,write⟩ := unpack ok
  obtain ⟨i,a,init,ra⟩ := fresh pre (of_decide_eq_true (guarded finite))
  have obj := init.allocate.holds
  have step := of_decide_eq_true (guarded write)
  obtain ⟨op,rt,result⟩ := DateTable.wrote ra.table obj step
  exact ⟨_,⟨n,i,a,ns,DateExpr.evaluated first,init,DateTable.time ra.table obj,
    arguments inputs,op,result⟩,ra.frame op.frame rt⟩

end JsProof.Test262.DateClip
