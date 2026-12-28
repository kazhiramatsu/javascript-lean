import Test262DateSetterOracle

/-!
Run updates and observations in one heap. The subject for a later
setter is the one left by the earlier statements unless the program
explicitly replaces it. Both the result and the current slot must match.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateSetter
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateStatic (Ready)
open DateRealm (Holds)
open DateTable (Table Wrote Read)
open TemporalLex (Tokens lexAll)
open GeneratorMeta (unpack guarded)

def step (current : Epoch) (q : Row) : Option Epoch := do
  let old ← reset current q.reset
  let a ← numericEdit q.method old q.args
  let next := a.slot old
  guard (q.expected.check a.result next)
  return next

def run : Epoch → List Row → Option Epoch
  | e,[] => some e
  | e,q::qs => do run (← step e q) qs

def check (p : Program) : Bool :=
  !p.rows.isEmpty && (p.start.eval >>= fun e => run e p.rows).isSome

def Action (r : Table) (fn : ObjectId) (w : World S) (i : ObjectId) (e : Epoch)
    (q : Row) (t : World S) (j : ObjectId) (v : Epoch) : Prop :=
  ∃ a old b result,
    Rebound r fn w i e q.reset a j old ∧
    Wrote r q.method a j q.args result b ∧
    Computed r fn b q.expected result v t ∧
    Holds r.realm t j v ∧ Read r t j .getTime v v

inductive Sequence (r : Table) (fn : ObjectId) :
    World S → ObjectId → Epoch → List Row → World S → ObjectId → Epoch → Prop where
  | done : Sequence r fn w i e [] w i e
  | more : Action r fn w i e q b j v → Sequence r fn b j v qs t k last →
      Sequence r fn w i e (q::qs) t k last

variable {S : Type} {r : Table} {fn i : ObjectId} {w : World S} {e : Epoch}

theorem action (pre : Ready r fn w) (obj : Holds r.realm w i e) {q v}
    (ok : step e q = some v) :
    ∃ t j, Action r fn w i e q t j v ∧ Ready r fn t ∧ Holds r.realm t j v := by
  rw [step] at ok
  obtain ⟨old,changed,ok⟩ := unpack ok
  obtain ⟨edit,write,ok⟩ := unpack ok
  obtain ⟨_,test,ok⟩ := unpack ok
  cases ok
  obtain ⟨a,j,before,ra,subject⟩ := rebound pre obj changed
  obtain ⟨op,ready,result⟩ := DateTable.wrote ra.table subject write
  have rb := ra.frame op.frame ready
  obtain ⟨t,goal,ext⟩ := computed rb (guarded test)
  have rt := rb.preserved ext
  have last := keep result ext
  exact ⟨t,j,⟨a,old,_,_,before,op,goal,last,DateTable.time rt.table last⟩,rt,last⟩

theorem sequence (pre : Ready r fn w) (obj : Holds r.realm w i e) {qs v}
    (ok : run e qs = some v) :
    ∃ t j, Sequence r fn w i e qs t j v ∧ Holds r.realm t j v := by
  induction qs generalizing i e w with
  | nil => cases ok; exact ⟨_,_,.done,obj⟩
  | cons q qs ih =>
    rw [run] at ok
    obtain ⟨x,next,rest⟩ := unpack ok
    obtain ⟨u,j,done,after,post⟩ := action pre obj next
    obtain ⟨t,k,steps,last⟩ := ih after post rest
    exact ⟨t,k,.more done steps,last⟩

def Executed (p : Program) (r : Table) (fn : ObjectId) (w : World S) : Prop :=
  ∃ i e a t j v, New r fn w p.start i e a ∧
    Sequence r fn a i e p.rows t j v ∧ Holds r.realm t j v

def Verified (p : Program) :=
  p.rows.isEmpty = false ∧ ∀ (S : Type) (r : Table) (fn : ObjectId) (w : World S),
    Ready r fn w → Executed p r fn w

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨rows,h⟩ := ok
  have result : ∃ v, (p.start.eval >>= fun e => run e p.rows) = some v := by
    cases res : (p.start.eval >>= fun e => run e p.rows) with
    | none => rw [res] at h; cases h
    | some v => exact ⟨v,rfl⟩
  obtain ⟨v,eq⟩ := result
  obtain ⟨e,created,steps⟩ := unpack eq
  refine ⟨rows,?_⟩
  intro S r fn w pre
  obtain ⟨i,a,init,after⟩ := fresh pre created
  obtain ⟨t,j,path,result⟩ := sequence after init.allocate.holds steps
  exact ⟨i,e,a,t,j,v,init,path,result⟩

theorem realized {p : Program} (ok : Verified p) :
    ∃ r fn, ∃ w : World Unit, Ready r fn w ∧ Executed p r fn w :=
  ⟨_,_,_,DateStatic.Example.ready (),ok.2 _ _ _ _ (DateStatic.Example.ready ())⟩

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.DateSetter
