import Test262TemporalTableNext

/-!
The outer array iterator is exhausted normally. Destructuring each
pair closes the inner iterator after its second element. Both sequences
run on the heap left by preceding iterations.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 2200000
namespace JsProof.Test262.TemporalTable
open Objects Objects.Temporal Iteration
open Enumerate (Fields)
open TemporalMonth (Realm Live Pair Opened Request Destructure destructure
  iter running position pushResult)
open TopLevel (Env)

abbrev Body (S : Type) :=
  Values.Text → Objects.Value → Env → World S → Env → World S → Prop

structure Rule (r : Realm) (p : TemporalMonth.Program) (body : Body S) where
  ready : World S → Values.Text × Objects.Value → Prop
  inv : Env → World S → Prop
  keep : ∀ {w t x}, ready w x → w.extendsHeap t → ready t x
  extend : ∀ {env w t}, inv env w → w.extendsHeap t → inv env t
  advance : ∀ {env w name val}, Live r p w → inv env w → ready w (name,val) →
    ∃ out t, body name val env w out t ∧ w.extendsHeap t ∧ inv out t

variable {S : Type} {r : Realm} {p : TemporalMonth.Program} {body : Body S}
  {w : World S} {i : ObjectId} {xs : Fields} {ids : List Objects.Value} {env : Env}

def Done (r : Realm) (i n : Nat) (w t : World S) :=
  let j := w.heap.nodes.length
  Indexed.Step (Indexed.plain (position r)) (running w i n) (j,Indexed.stopped (running t i n)) ∧
  Indexed.read t.heap j IteratorResult.doneKey = some (.primitive (.flag true)) ∧ w.extendsHeap t

inductive Traverse (r : Realm) (body : Body S) (i : ObjectId) :
    Nat → Fields → Env → World S → Env → World S → Prop where
  | finish {n env w t} : Done r i n w t → Traverse r body i n [] env w env t
  | step {n name val rest env mid out w a b u t j} :
      Request r i n w (.object j) a →
      Destructure r a j (.primitive (.text name)) val b →
      body name val env b mid u →
      Traverse r body i (n+1) rest mid u out t →
      Traverse r body i n ((name,val)::rest) env w out t

theorem splitPair {w : World S} {name val j} (live : Live r p w)
    (h : Pair r w j (.primitive (.text name)) val) :
    ∃ b, Destructure r w j (.primitive (.text name)) val b ∧ w.extendsHeap b := by
  obtain ⟨b,opened⟩ := destructure live h
  obtain ⟨i,x,y,a,f,s,c,e⟩ := opened
  exact ⟨b,⟨i,x,y,a,f,s,c,e⟩,e⟩

theorem indexCons {pre : List Objects.Value} {v : Objects.Value} :
    Arrays.slot ((pre ++ v::ids).map some) pre.length = some v := by
  induction pre with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem traverse (rule : Rule r p body) (small : ids.length ≤ Arrays.maxLength)
    (all : List Objects.Value) (max : all.length ≤ Arrays.maxLength)
    (pre : List Objects.Value) (eq : all = pre ++ ids)
    (live : Live r p w) (atArray : ArrayAt r w i all) (cells : Pairs r w xs ids)
    (good : rule.inv env w) (each : ∀ x ∈ xs, rule.ready w x) :
    ∃ out t, Traverse r body i pre.length xs env w out t ∧ w.extendsHeap t ∧ rule.inv out t := by
  induction xs generalizing w env ids pre with
  | nil =>
    cases cells
    rw [List.append_nil] at eq
    subst pre
    have done := stop atArray max
    exact ⟨env,_,.finish done,done.2.2,rule.extend good done.2.2⟩
  | cons kv tail ih =>
    obtain ⟨name,val⟩ := kv
    cases cells with
    | @cons _ _ _ j more pair linked =>
      have lt : pre.length < all.length := by
        rw [eq,List.length_append,List.length_cons,Nat.add_succ]
        exact Nat.lt_succ_of_le (Nat.le_add_right ..)
      have read : Arrays.slot (all.map some) pre.length = some (.object j) := by rw [eq]; exact indexCons
      have got := pull atArray max lt (present r max lt read)
      have e := got.2.2.2
      obtain ⟨b,split,f⟩ := splitPair (live.keep e) (pair.keep e)
      have ef := World.append e f
      obtain ⟨mid,u,run,g,next⟩ := rule.advance (live.keep ef) (rule.extend good ef)
        (rule.keep (each _ (List.mem_cons_self ..)) ef)
      have before := World.append ef g
      have after : all = (pre ++ [.object j]) ++ more := by rw [eq,List.append_assoc]; rfl
      have size : more.length ≤ Arrays.maxLength :=
        Nat.le_trans (Nat.le_succ _) small
      obtain ⟨out,t,walk,last,post⟩ := ih size _ after (live.keep before)
        (atArray.keep before) (linked.keep before) next (fun x hx =>
          rule.keep (each x (List.mem_cons_of_mem _ hx)) before)
      rw [List.length_append] at walk
      exact ⟨out,t,.step got split run walk,World.append before last,post⟩

end JsProof.Test262.TemporalTable
