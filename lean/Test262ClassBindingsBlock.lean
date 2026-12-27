import Test262ClassBindingsProperties

/-!
A class static block executes in a fresh function environment. Local
bindings in this grammar have constant initializers and no writes, so
the two kinds of local storage can share an immutable projection. The
caller state does not retain a block's local variable record.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

def matchesLocal (l : Option Local) (x : String) : Bool :=
  l.any (fun binding => decide (binding.name = x))

def outerRead (s : State) (x : String) : Option V := do
  let .value v ← s.get .inside x | none
  return v

def blockRead (s : State) (l : Option Local) (x : String) : Option V :=
  match l with
  | some localVar => if localVar.name = x then some (.scalar localVar.value) else outerRead s x
  | none => outerRead s x

theorem local_read (s : State) (l : Local) :
    blockRead s (some l) l.name = some (.scalar l.value) := by
  rw [blockRead,ite_eq_left rfl]

theorem block_scope (s : State) (l : Local) {v : V}
    (outer : s.get .inside l.name = some (.value v)) :
    blockRead s (some l) l.name = some (.scalar l.value) ∧
    blockRead s none l.name = some v := by
  refine ⟨local_read s l,?_⟩
  rw [blockRead,outerRead,outer]
  rfl

def Expr.eval (d : Definition) (s : State) (l : Option Local) : Expr → Option V
  | .scalar v => some (.scalar v)
  | .read x => blockRead s l x
  | .receiver => some .constructor
  | .newTarget => some (.scalar .undef)
  | .functionName => some (.scalar (.text (units d.form.display)))
  | .parent k => (inherited s k).map V.scalar
  | .hidden owner k => do
    let target ← blockRead s l owner
    return .scalar (← ClassBindings.hidden d s target k)

theorem hidden_actual {d s l x k result}
    (ok : Expr.eval d s l (.hidden x k) = some result) :
    blockRead s l x = some .constructor ∧ ∃ value entry, result = .scalar value ∧
      Defaults.lookup k s.secrets = some value ∧
      Classes.PrivateScope.Resolves k [d.privateEnv] entry ∧ entry.owner = 0 := by
  rw [Expr.eval] at ok
  obtain ⟨receiver,read,ok⟩ := Defaults.splitBind ok
  obtain ⟨value,hit,done⟩ := Defaults.splitBind ok
  cases done
  obtain ⟨rfl,exists_,entry,name,owner⟩ := hidden_read hit
  exact ⟨read,value,entry,rfl,exists_,name,owner⟩

def write (s : State) (l : Option Local) (x : String) (v : V) : Option State := do
  guard (!matchesLocal l x && !s.captured .inside x)
  s.bind x v

inductive Boundary where
  | normal (s : State)
  | thrown (s : State)
  deriving Repr

def Boundary.state : Boundary → State
  | .normal s | .thrown s => s

def Command.run (d : Definition) (s : State) (l : Option Local) : Command → Option Boundary
  | .assign x e => do
    let v ← e.eval d s l
    return .normal (← write s l x v)
  | .raise x => do
    let .errorObject ← blockRead s l x | none
    return .thrown s

def commands (d : Definition) (l : Option Local) (s : State) :
    List Command → Option Boundary
  | [] => some (.normal s)
  | c::rest => do
    match ← c.run d s l with
    | .thrown t => return .thrown t
    | .normal t => commands d l t rest

inductive Trace (d : Definition) (l : Option Local) : State → List Command → Boundary → Prop where
  | done : Trace d l s [] (.normal s)
  | assign : Expr.eval d s l expr = some v → write s l x v = some t →
      Trace d l t rest result → Trace d l s (.assign x expr :: rest) result
  | raise : blockRead s l x = some .errorObject → Trace d l s (.raise x :: rest) (.thrown s)

theorem command_assign {d s l x e v t} (read : Expr.eval d s l e = some v)
    (wrote : write s l x v = some t) : Command.run d s l (.assign x e) = some (.normal t) := by
  rw [Command.run,read]
  change (write s l x v >>= fun next => some (Boundary.normal next)) = _
  rw [wrote]; rfl

theorem commands_iff {d l s cs result} :
    commands d l s cs = some result ↔ Trace d l s cs result := by
  constructor
  · induction cs generalizing s with
    | nil => intro ok; cases ok; exact .done
    | cons c cs ih =>
      intro ok
      rw [commands] at ok
      obtain ⟨step,did,ok⟩ := Defaults.splitBind ok
      cases c with
      | assign x expr =>
        rw [Command.run] at did
        obtain ⟨v,seen,did⟩ := Defaults.splitBind did
        obtain ⟨next,wrote,did⟩ := Defaults.splitBind did
        cases did
        exact .assign seen wrote (ih ok)
      | raise x =>
        rw [Command.run] at did
        obtain ⟨v,seen,did⟩ := Defaults.splitBind did
        cases v <;> cases did
        cases ok
        exact .raise seen
  · intro proof
    induction proof with
    | done => rfl
    | assign seen wrote _ ih =>
      rw [commands,command_assign seen wrote]
      exact ih
    | raise seen => rw [commands,Command.run,seen]; rfl

theorem thrown_suffix (d : Definition) {s l x} (seen : blockRead s l x = some .errorObject)
    (rest : List Command) : commands d l s (.raise x :: rest) = some (.thrown s) :=
  commands_iff.mpr (.raise seen)
end JsProof.Test262.ClassBindings
