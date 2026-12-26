import Syntax

/- Closed CESK-style fragment, with no mutable store. A call enters the
   trace only once all its arguments have finished. The trace is newest
   first and is distinct from any accesses to the external world. -/
set_option backward.match.sparseCases false

namespace JsProof

abbrev Env := List (String × Value)

structure Invocation where
  name : String
  args : List Value
  deriving Repr

abbrev History := List Invocation

inductive Frame where
  | neg
  | left (op : Op) (rhs : Expr) (env : Env)
  | right (op : Op) (v : Value)
  | branch (yes no : Expr) (env : Env)
  | bind (name : String) (body : Expr) (env : Env)
  | arg (f : Function) (rev : List Value) (rest : List Expr) (env : Env)
  deriving Repr

abbrev Stack := List Frame

inductive State where
  | eval (env : Env) (e : Expr) (stack : Stack) (calls : History)
  | resume (c : Completion) (stack : Stack) (calls : History)
  deriving Repr

def State.history : State → History
  | .eval _ _ _ tr | .resume _ _ tr => tr

def start (f : Function) (args : List Value) :=
  State.eval (f.params.zip args) f.body [] []

def enter (f : Function) (args : List Value) (k : Stack) (tr : History) :=
  State.eval (f.params.zip args) f.body k (⟨f.name, args⟩ :: tr)

def Op.strict : Op → Bool
  | .andOp | .orOp => false
  | _ => true

-- Define truncation without invoking a division operation. The magnitude
-- lies between consecutive multiples, with the sign fixed by the operands.
def signedQuotient (a b : Int) (m : Nat) : Int :=
  match a, b with
  | .ofNat _, .ofNat _ | .negSucc _, .negSucc _ => .ofNat m
  | _, _ => -Int.ofNat m

def Truncated (a b q : Int) : Prop :=
  ∃ m : Nat, m * b.natAbs ≤ a.natAbs ∧ a.natAbs < (m + 1) * b.natAbs ∧
    q = signedQuotient a b m

-- Arithmetic is partial on ill-typed operands. JS division by zero has a
-- perfectly well-defined abrupt completion, including for the dividend 0n.
inductive Arithmetic : Op → Value → Value → Completion → Prop where
  | add : Arithmetic .add (.big x) (.big y) (.ret (.big (x + y)))
  | sub : Arithmetic .sub (.big x) (.big y) (.ret (.big (x - y)))
  | mul : Arithmetic .mul (.big x) (.big y) (.ret (.big (x * y)))
  | zero : Arithmetic .div (.big x) (.big 0) .rangeError
  | div : y ≠ 0 → Truncated x y q → Arithmetic .div (.big x) (.big y) (.ret (.big q))
  | eq : Arithmetic .eq x y (.ret (.boolean (x.eqv y)))

-- Independent rules, with neither an evaluation budget nor a contract oracle.
inductive Step (p : Program) : State → State → Prop where
  | lit : Step p (.eval ρ (.lit v) k tr) (.resume (.ret v) k tr)
  | var : ρ.lookup x = some v →
      Step p (.eval ρ (.var x i) k tr) (.resume (.ret v) k tr)
  | neg : Step p (.eval ρ (.neg a) k tr) (.eval ρ a (.neg :: k) tr)
  | bin : Step p (.eval ρ (.bin op a b) k tr) (.eval ρ a (.left op b ρ :: k) tr)
  | cond : Step p (.eval ρ (.cond c a b) k tr) (.eval ρ c (.branch a b ρ :: k) tr)
  | bind : Step p (.eval ρ (.bind x i a b) k tr) (.eval ρ a (.bind x b ρ :: k) tr)
  | call : lookup p x = some f →
      Step p (.eval ρ (.call x i []) k tr) (enter f [] k tr)
  | firstArg : lookup p x = some f →
      Step p (.eval ρ (.call x i (a :: as)) k tr) (.eval ρ a (.arg f [] as ρ :: k) tr)
  | nextArg : Step p (.resume (.ret v) (.arg f rev (a :: as) ρ :: k) tr)
      (.eval ρ a (.arg f (v :: rev) as ρ :: k) tr)
  | enterBody : Step p (.resume (.ret v) (.arg f rev [] ρ :: k) tr)
      (enter f (v :: rev).reverse k tr)
  | localValue : Step p (.resume (.ret v) (.bind x b ρ :: k) tr) (.eval ((x,v) :: ρ) b k tr)
  | negative : Step p (.resume (.ret (.big v)) (.neg :: k) tr) (.resume (.ret (.big (-v))) k tr)
  | yes : v.truth = true →
      Step p (.resume (.ret v) (.branch a b ρ :: k) tr) (.eval ρ a k tr)
  | no : v.truth = false →
      Step p (.resume (.ret v) (.branch a b ρ :: k) tr) (.eval ρ b k tr)
  | andSkip : v.truth = false →
      Step p (.resume (.ret v) (.left .andOp b ρ :: k) tr) (.resume (.ret v) k tr)
  | andNext : v.truth = true →
      Step p (.resume (.ret v) (.left .andOp b ρ :: k) tr) (.eval ρ b k tr)
  | orSkip : v.truth = true →
      Step p (.resume (.ret v) (.left .orOp b ρ :: k) tr) (.resume (.ret v) k tr)
  | orNext : v.truth = false →
      Step p (.resume (.ret v) (.left .orOp b ρ :: k) tr) (.eval ρ b k tr)
  | strict : op.strict = true →
      Step p (.resume (.ret v) (.left op b ρ :: k) tr) (.eval ρ b (.right op v :: k) tr)
  | apply : Arithmetic op v w c →
      Step p (.resume (.ret w) (.right op v :: k) tr) (.resume c k tr)
  | abrupt : Step p (.resume .rangeError (fr :: k) tr) (.resume .rangeError k tr)

def calculate : Op → Value → Value → Option Completion
  | .eq, x, y => some (.ret (.boolean (x.eqv y)))
  | .add, .big x, .big y => some (.ret (.big (x + y)))
  | .sub, .big x, .big y => some (.ret (.big (x - y)))
  | .mul, .big x, .big y => some (.ret (.big (x * y)))
  | .div, .big x, .big y =>
    if y = 0 then some .rangeError else some (.ret (.big (Int.tdiv x y)))
  | _, _, _ => none

def tick (p : Program) : State → Option State
  | .eval ρ e k tr => match e with
    | .lit v => some (.resume (.ret v) k tr)
    | .var x _ => (ρ.lookup x).map fun v => .resume (.ret v) k tr
    | .neg a => some (.eval ρ a (.neg :: k) tr)
    | .bin op a b => some (.eval ρ a (.left op b ρ :: k) tr)
    | .cond c a b => some (.eval ρ c (.branch a b ρ :: k) tr)
    | .bind x _ a b => some (.eval ρ a (.bind x b ρ :: k) tr)
    | .call name _ args => (lookup p name).map fun f => match args with
      | [] => enter f [] k tr
      | a :: as => .eval ρ a (.arg f [] as ρ :: k) tr
  | .resume _ [] _ => none
  | .resume .rangeError (_ :: k) tr => some (.resume .rangeError k tr)
  | .resume (.ret v) (fr :: k) tr => match fr with
    | .neg => match v with
      | .big i => some (.resume (.ret (.big (-i))) k tr)
      | _ => none
    | .left .andOp b ρ =>
      if v.truth then some (.eval ρ b k tr) else some (.resume (.ret v) k tr)
    | .left .orOp b ρ =>
      if v.truth then some (.resume (.ret v) k tr) else some (.eval ρ b k tr)
    | .left op b ρ => some (.eval ρ b (.right op v :: k) tr)
    | .right op u => (calculate op u v).map fun c => .resume c k tr
    | .branch a b ρ => some (.eval ρ (if v.truth then a else b) k tr)
    | .bind x b ρ => some (.eval ((x,v) :: ρ) b k tr)
    | .arg f rev [] _ => some (enter f (v :: rev).reverse k tr)
    | .arg f rev (a :: as) ρ => some (.eval ρ a (.arg f (v :: rev) as ρ :: k) tr)

inductive Attempt where
  | done (out : Completion) (calls : History)
  | exhausted
  | stuck
  deriving Repr

def stop : State → Attempt → Attempt
  | .resume c [] tr, _ => .done c tr
  | _, fallback => fallback

def run (p : Program) : Nat → State → Attempt
  | 0, s => stop s .exhausted
  | n+1, s => match tick p s with
    | none => stop s .stuck
    | some t => run p n t

inductive Path (p : Program) : State → State → Prop where
  | refl : Path p s s
  | more : Step p s t → Path p t u → Path p s u

def Exec (p : Program) (s : State) (out : Completion) (calls : History) :=
  Path p s (.resume out [] calls)

end JsProof
