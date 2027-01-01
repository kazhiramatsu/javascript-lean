import FlowKeyedTableInvoke

/-!
The normal return value is the next receiver. TypeError ends
the chain immediately with all effects of the executed prefix.
The profile does not include arbitrary thrown objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedTableComposition
open Values Objects Flow.Linear KeyedTable
open GeneratorMeta (V key flag num)
open Keyed (Method)
open KeyedGate (Trace)
variable {s t : KeyedTable.State} {i : ObjectId} {v : V} {out : Reply} {args : List V}
  {b : Brand} {target : Target} {m : Method} {c : Call} {e : KeyedTable.Expr}
  {xs ys : List Command} {p : KeyedTable.Program} {strict : Bool}


def start : Base → Plan V
  | .leaf v => atom v
  | .construct c items => constructPlan c items

theorem start_eq (s : KeyedTable.State) (term : Base) : effect (start term) s = base s term := by
  cases term with
  | leaf _ => exact atom_eq ..
  | construct _ _ => exact construct_eq ..

def calls (v : V) : List Call → Plan Reply
  | [] => .done (.normal v)
  | c::cs =>
    match v with
    | .object id => (send id c).bind fun
      | .normal next => calls next cs
      | .typeError => .done .typeError
      | .throwValue _ => .blocked "unsupported throw"
    | _ => .blocked "call requires object"

theorem calls_eq (v : V) (cs : List Call) (s : KeyedTable.State) :
    effect (calls v cs) s = chain s v cs := by
  induction cs generalizing v s with
  | nil => rfl
  | cons c cs ih =>
    cases v with
    | object id =>
      rw [calls,Flow.Linear.sequence,send_eq,chain]
      apply continue_eq
      rintro ⟨answer,t⟩
      cases answer with
      | normal w => exact ih w t
      | _ => rfl
    | _ => rfl

theorem calls_iff {cs : List Call} :
    Trace (calls v cs) s out t ↔ Chained s v cs out t := by
  rw [Trace,trace_iff,calls_eq,chain_iff]

theorem chain_split {left right : List Call} :
    Chained s v (left ++ right) out t ↔
      (∃ w u, Chained s v left (.normal w) u ∧ Chained u w right out t) ∨
      (out = .typeError ∧ Chained s v left .typeError t) := by
  induction left generalizing s v with
  | nil =>
    constructor
    · intro ok;exact .inl ⟨_,_,.done,ok⟩
    · rintro (⟨_,_,start,tail⟩ | ⟨_,bad⟩)
      · cases start;exact tail
      · cases bad
  | cons c cs ih =>
    rw [List.cons_append]
    constructor
    · intro ok
      cases ok with
      | stop call => exact .inr ⟨rfl,.stop call⟩
      | next call later =>
        rcases ih.mp later with ⟨w,u,pre,tail⟩ | ⟨err,pre⟩
        · exact .inl ⟨w,u,.next call pre,tail⟩
        · exact .inr ⟨err,.next call pre⟩
    · rintro (⟨w,u,pre,tail⟩ | ⟨rfl,pre⟩)
      · cases pre with
        | next call later => exact .next call (ih.mpr (.inl ⟨w,u,later,tail⟩))
      · cases pre with
        | next call later => exact .next call (ih.mpr (.inr ⟨rfl,later⟩))
        | stop call => exact .stop call

theorem calls_append {left right : List Call} :
    Trace (calls v (left ++ right)) s out t ↔
      (∃ w u, Trace (calls v left) s (.normal w) u ∧ Trace (calls w right) u out t) ∨
      (out = .typeError ∧ Trace (calls v left) s .typeError t) := by
  rw [calls_iff,chain_split]
  exact or_congr (exists_congr fun _ => exists_congr fun _ =>
    and_congr calls_iff.symm calls_iff.symm) (and_congr_right fun _ => calls_iff.symm)

def expression (e : KeyedTable.Expr) : Plan Reply := (start e.base).bind fun v => calls v e.calls

theorem expression_eq (s : KeyedTable.State) (e : KeyedTable.Expr) :
    effect (expression e) s = eval s e := by
  rw [expression,Flow.Linear.sequence,start_eq,eval]
  apply continue_eq
  rintro ⟨v,t⟩;exact calls_eq ..

theorem expression_iff : Trace (expression e) s out t ↔ Evaluates s e out t := by
  rw [Trace,trace_iff,expression_eq,eval_iff]

theorem failure (ok : Trace (expression e) s .typeError t) :
    ∃ u target m args k v, Trace (invokePlan target m args) u .typeError t ∧
      request args m = some (.store k v) ∧ Keyed.keyFor u.reg target.kind k = none ∧
      ∀ j, t.table j = u.table j := by
  obtain ⟨u,target,m,args,k,v,inv,bad⟩ := (expression_iff.mp ok).failure
  exact ⟨u,target,m,args,k,v,invoked.mpr inv,bad⟩

end JsProof.Test262.KeyedTableComposition
