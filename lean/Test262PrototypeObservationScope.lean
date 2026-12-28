import Test262PrototypeObservationBound

/-! Static roles prevent hidden function calls and distinguish the
pinned helper binding from a genuinely local flag in a Script that
does not include propertyHelper.js. Loop variables are unobservable. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeObservation
open DescriptorView (Term Family)
open DescriptorScripts (Statement)

inductive Role where
  | scalar | ordinary | functionTarget | loop
  deriving DecidableEq

abbrev Context := List (String × Role)

def names : Item → Context
  | .regular (.declare x (some (.instance ref))) =>
    [(x,if ref == DescriptorReceiver.functionSource then .functionTarget else .ordinary)]
  | .regular (.declare x _) => [(x,.scalar)]
  | .regular (.enumerate x ..) => [(x,.loop)]
  | .bound x _ => [(x,.ordinary)]
  | _ => []

def named (ctx : Context) (role : Role) (x : String) :=
  decide (ctx.lookup x = some role)

def receiver (ctx : Context) (x : String) :=
  namespaceRef x || named ctx .ordinary x || named ctx .functionTarget x

def key : Term → Bool
  | .scalar (.constant (.text n)) => fresh n
  | _ => false

def prototype (x : String) :=
  x == Family.object.target || x == Family.boolean.target ||
    x == Family.regexp.target || x == DescriptorReceiver.functionTarget

def parent (x : String) :=
  x == Family.boolean.owner || x == Family.regexp.owner ||
    x == DescriptorReceiver.functionSource

def expr (ctx : Context) : Term → Bool
  | .name x => named ctx .scalar x
  | .scalar _ => true
  | .negative arg => expr ctx arg
  | .member (.name x) k | .apply .own (.name x) k _ => receiver ctx x && key k
  | .equal _ a b => expr ctx a && expr ctx b
  | _ => false

def member (ctx : Context) : Term → Bool
  | .scalar _ => true
  | .closure (.read x) | .closure (.write x) => named ctx .scalar x
  | .closure (.constant _) => true
  | _ => false

def fields (ctx : Context) : Term → Bool
  | .literal => true
  | .field before n v => DescriptorView.descriptorName n && member ctx v && fields ctx before
  | _ => false

def allowed (ctx : Context) : Item → Bool
  | .bound _ target => named ctx .functionTarget target
  | .regular s =>
    match s with
    | .act (.evaluate (.apply (.define false) (.name x) k attrs)) =>
      prototype x && key k && fields ctx attrs
    | .act (.write (.name x) k (.scalar _)) => receiver ctx x && key k
    | .declare _ (some (.instance allocator)) => parent allocator
    | .declare _ (some (.scalar _)) => true
    | .enumerate _ x k marker => receiver ctx x && fresh k && named ctx .scalar marker
    | .same _ a b => expr ctx a && expr ctx b
    | .check condition => expr ctx condition
    | .probe (.writable _) (.name x) k check none =>
      receiver ctx x && key k && key check
    | _ => false

theorem reserved_key (ctx : Context) (x : String) (value : DescriptorScripts.Scalar) :
    allowed ctx (.regular (.act (.write (.name x)
      (DescriptorScripts.string (Assignments.ascii "bind")) (.scalar value)))) = false := by
  change (receiver ctx x && false) = false
  exact Bool.and_false _

theorem target_binding {ctx dest target} (ok : allowed ctx (.bound dest target) = true) :
    ctx.lookup target = some Role.functionTarget := of_decide_eq_true ok

end JsProof.Test262.PrototypeObservation
