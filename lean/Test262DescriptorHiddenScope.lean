import Test262DescriptorHiddenLoop

/-! Acyclic ordinary source objects and descriptor snapshots. A later
statement can observe the final loop variable. Neither computed keys
nor changes to the iterated heap are accepted inside a loop. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorHidden
open DescriptorView (Term)
open DescriptorScripts (Statement)
open PrototypeChain (key unique)

inductive Role where
  | root | snapshot | function | cell | cursor
  deriving DecidableEq

abbrev Context := List (String × Role)

def names : Item → Context
  | .regular (.declare x (some .literal))
  | .regular (.declare x (some (.apply .create ..))) => [(x,.root)]
  | .regular (.declare x (some (.closure _))) => [(x,.function)]
  | .regular (.declare x (some (.apply .descriptor ..))) => [(x,.snapshot)]
  | .regular (.declare x _) => [(x,.cell)]
  | .loop x .. => [(x,.cursor)]
  | _ => []

def named (ctx : Context) (role : Role) (x : String) :=
  decide (ctx.lookup x = some role)

def condition (ctx : Context) : Term → Bool
  | .name x => named ctx .cell x || named ctx .cursor x
  | .scalar _ => true
  | .member (.name x) k => named ctx .snapshot x && key k
  | .apply .own (.name x) k _ => (named ctx .root x || named ctx .snapshot x) && key k
  | .negative e => condition ctx e
  | _ => false

def fields (ctx : Context) : Term → Bool
  | .literal => true
  | .field prev k v =>
    DescriptorView.descriptorName k && fields ctx prev &&
      match v with
      | .name x => named ctx .function x
      | .scalar _ => true
      | _ => false
  | _ => false

def allowed (ctx : Context) : Item → Bool
  | .loop _ obj _ => named ctx .root obj
  | .regular s =>
    match s with
    | .declare _ (some .literal) => true
    | .declare _ (some (.apply .create (.name x) (.scalar (.constant .undef)) _)) =>
      named ctx .root x
    | .declare _ (some (.closure (.constant _))) => true
    | .declare _ (some (.closure (.write x))) => named ctx .cell x
    | .declare _ (some (.apply .descriptor (.name x) k _)) => named ctx .root x && key k
    | .declare _ (some e) | .check e => condition ctx e
    | .same _ a b => condition ctx a && condition ctx b
    | .act (.evaluate (.apply (.define false) (.name x) k d)) =>
      named ctx .root x && key k && fields ctx d
    | _ => false

def observes : Item → Bool
  | .loop .. => true
  | _ => false

def defines : Item → Bool
  | .regular (.act (.evaluate (.apply (.define _) ..))) => true
  | _ => false

def safe (p : List Item) :=
  let ctx := p.flatMap names
  unique (ctx.map Prod.fst) && p.any defines && p.all (allowed ctx)

theorem guarded {p} (ok : safe p = true) :
    let ctx := p.flatMap names
    unique (ctx.map Prod.fst) = true ∧ p.any defines = true ∧ p.all (allowed ctx) = true := by
  simp only [safe,Bool.and_eq_true] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

end JsProof.Test262.DescriptorHidden
