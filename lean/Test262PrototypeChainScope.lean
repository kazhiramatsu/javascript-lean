import Test262PrototypeChainLoop

/-! Ordinary user objects can appear in prototype positions. A Date
construction in this language yields a fresh identity only. Neither
a Date's payload nor any of its properties can be inspected. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeChain
open DescriptorScripts (Statement Action)
open DescriptorView (Term Family)

inductive Role where
  | cell | tree | stamp | index
  deriving DecidableEq

abbrev Context := List (String × Role)

def names : Item → Context
  | .regular (.declare x (some .literal)) => [(x,.tree)]
  | .regular (.declare x (some (.apply .create ..))) => [(x,.tree)]
  | .regular (.declare x (some (.instance _))) => [(x,.stamp)]
  | .regular (.declare x _) => [(x,.cell)]
  | .loop x .. => [(x,.index)]
  | _ => []

def unique : List String → Bool
  | [] => true
  | x::xs => !xs.contains x && unique xs

def named (ctx : Context) (role : Role) (x : String) :=
  decide (ctx.lookup x = some role)

def safeName (name : Values.Text) :=
  DescriptorScripts.ordinaryName name && name != Assignments.ascii shadow

def key : Term → Bool
  | .scalar (.constant (.text name)) => safeName name
  | _ => false

def expr (ctx : Context) : Term → Bool
  | .scalar _ => true
  | .name x => named ctx .cell x || named ctx .stamp x
  | .member (.name x) k | .apply .own (.name x) k _ => named ctx .tree x && key k
  | .negative v => expr ctx v
  | .logicalAnd l r | .equal _ l r => expr ctx l && expr ctx r
  | _ => false

def member (ctx : Context) : Term → Bool
  | .scalar _ | .closure (.constant _) => true
  | .closure (.read x) | .closure (.write x) => named ctx .cell x
  | _ => false

def attributes (ctx : Context) : Term → Bool
  | .literal => true
  | .field prior name v =>
    DescriptorView.descriptorName name && member ctx v && attributes ctx prior
  | _ => false

def write (ctx : Context) : Action → Bool
  | .write (.name obj) k v => named ctx .tree obj && key k && expr ctx v
  | _ => false

def allowed (ctx : Context) : Item → Bool
  | .loop _ obj branches =>
    named ctx .tree obj && !branches.isEmpty &&
      branches.all (fun b => safeName b.1 && named ctx .cell b.2)
  | .regular s =>
    match s with
    | .declare _ (some .literal) => true
    | .declare _ (some (.instance owner)) => owner == Family.date.owner
    | .declare _ (some (.apply .create (.name base) (.scalar (.constant .undef)) _)) =>
      named ctx .tree base
    | .declare _ (some v) | .check v => expr ctx v
    | .same _ l r => expr ctx l && expr ctx r
    | .act (.evaluate (.apply (.define false) (.name target) k attrs)) =>
      named ctx .tree target && key k && attributes ctx attrs
    | .act a | .caught false a => write ctx a
    | .probe (.writable _) (.name x) k other none =>
      named ctx .tree x && key k && key other
    | _ => false

theorem opaque_identity {ctx x} (stamp : named ctx .stamp x = true)
    (k : Term) (branches : List Branch) :
    expr ctx (.member (.name x) k) = false ∧
    allowed ctx (.loop "i" x branches) = false := by
  have hit := of_decide_eq_true stamp
  rw [expr,allowed,named,hit]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.PrototypeChain
