import Test262DateRealm
import Test262GlobalNames
import ObjectDateRead

/-!
Integral expressions in Date constructor arguments. Evaluate references
in declaration order. The grammar admits a product or an additive chain,
never a mixture with ambiguous precedence. Signed zero is collapsed only
for inputs that proceed to integral Date arithmetic.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateExpr
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open TemporalLex (take word Reader Tokens)
open GeneratorMeta (unpack guarded)

abbrev Env := List (String × Int)

inductive Ref where
  | literal (n : Int)
  | localVar (name : String)
  deriving Lean.ToExpr

inductive Op where
  | mul | add | sub
  deriving Lean.ToExpr

structure Expr where
  head : Ref
  rest : List (Op × Ref)
  deriving Lean.ToExpr

abbrev Decl := String × Expr

def lookup (env : Env) (name : String) : Option Int :=
  (env.find? fun a => a.1 == name).map Prod.snd

def Ref.eval (env : Env) : Ref → Option Int
  | .literal n => if exact n then some n else none
  | .localVar x => lookup env x

def Op.result (x y : Int) : Op → Int
  | .add => x + y
  | .sub => x - y
  | .mul => x * y

def run (env : Env) : Int → List (Op × Ref) → Option Int
  | a,[] => some a
  | a,(op,y)::tail => do
    let n := op.result a (← y.eval env)
    guard (exact n)
    run env n tail

def Expr.eval (env : Env) (e : Expr) := e.head.eval env >>= fun a => run env a e.rest

def declare : Env → List Decl → Option Env
  | env,[] => some env
  | env,(name,e)::ds => do
    guard (Realm.scriptIdentifier name && (lookup env name).isNone)
    let n ← e.eval env
    declare ((name,n)::env) ds

inductive Steps (env : Env) : Int → List (Op × Ref) → Int → Prop where
  | done : Steps env n [] n
  | step : y.eval env = some b → exact (op.result a b) = true →
      Steps env (op.result a b) xs n → Steps env a ((op,y)::xs) n

theorem steps {env a xs n} (ok : run env a xs = some n) : Steps env a xs n := by
  induction xs generalizing a with
  | nil => cases ok; exact .done
  | cons entry xs ih =>
    obtain ⟨op,y⟩ := entry
    rw [run] at ok
    obtain ⟨b,read,ok⟩ := unpack ok
    obtain ⟨_,safe,ok⟩ := unpack ok
    exact .step read (guarded safe) (ih ok)

def Evaluated (env : Env) (e : Expr) (n : Int) : Prop :=
  ∃ a, e.head.eval env = some a ∧ Steps env a e.rest n

theorem evaluated {env e n} (ok : Expr.eval env e = some n) : Evaluated env e n := by
  obtain ⟨a,read,ok⟩ := unpack ok
  exact ⟨a,read,steps ok⟩

inductive Declared : Env → List Decl → Env → Prop where
  | done : Declared env [] env
  | cons : Realm.scriptIdentifier name = true → (lookup env name).isNone = true →
      Evaluated env e n → Declared ((name,n)::env) ds final → Declared env ((name,e)::ds) final

theorem declared {env ds final} (ok : declare env ds = some final) : Declared env ds final := by
  induction ds generalizing env with
  | nil => cases ok; exact .done
  | cons entry ds ih =>
    obtain ⟨name,e⟩ := entry
    rw [declare] at ok
    obtain ⟨_,fresh,ok⟩ := unpack ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (guarded fresh)
    obtain ⟨n,read,ok⟩ := unpack ok
    exact .cons a b (evaluated read) (ih ok)

namespace Parser

def signed : Reader Int
  | ⟨.js (.number n),_⟩::t => some (n,t)
  | ⟨.js .minus,_⟩::⟨.js (.number n),_⟩::t => some (-Int.ofNat n,t)
  | _ => none

def term : Reader Ref
  | ⟨.js (.number n),_⟩::t => some (.literal n,t)
  | ts => do
    let (x,t) ← word ts
    return (.localVar x,t)

def op : Reader Op
  | ⟨.js .plus,_⟩::t => some (.add,t)
  | ⟨.js .minus,_⟩::t => some (.sub,t)
  | ⟨.js .star,_⟩::t => some (.mul,t)
  | _ => none

def more (product : Bool) : Nat → Reader (List (Op × Ref))
  | 0 => fun _ => none
  | n+1 => fun t => do
    let some (o,s) := op t | return ([],t)
    guard (product == (match o with | .mul => true | _ => false))
    let (v,s) ← term s
    let (rest,s) ← more product n s
    return ((o,v)::rest,s)

def expr (ts : Tokens) : Option (Expr × Tokens) := do
  let (v,t) ← if let some (n,t) := signed ts then some (Ref.literal n,t) else term ts
  let (xs,t) ← more (take [.star] t).isSome t.length t
  return (⟨v,xs⟩,t)

def variables : Nat → Reader (List Decl)
  | 0 => fun _ => none
  | n+1 => fun t => do
    let some s := take [.word "var"] t | return ([],t)
    let (x,s) ← word s
    let (e,s) ← expr (← take [.eq] s)
    let (xs,s) ← variables n (← take [.semi] s)
    return ((x,e)::xs,s)

end Parser

end JsProof.Test262.DateExpr
