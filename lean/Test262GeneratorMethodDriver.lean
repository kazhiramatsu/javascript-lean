import Test262GeneratorMethodResult

/-!
Sequential Script commands share a single store. Reserving a var
performs no initializer, and a later assignment requires a prior slot.
Initial references to declarations later in the Script are unsupported.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

structure Report where
  memory : Memory
  events : List Event
  deriving Repr

def Memory.reserve (h : Memory) (xs : List String) :=
  xs.foldl (fun a x => a.install x (.data .undef)) h

def Memory.register (h : Memory) (defs : List Definition) : Memory :=
  {h with definitions := defs ++ h.definitions}

def Memory.save (h : Memory) (declare : Bool) (x : String) (v : Slot) : Option Memory :=
  if declare then some (h.install x v) else h.write x v

def step (h : Memory) : Command → Option Report
  | .reserve xs => some ⟨h.reserve xs,[]⟩
  | .define _ defs => some ⟨h.register defs,[]⟩
  | .set declare x e => do
    let r ← e.eval h
    return ⟨← r.memory.save declare x r.value,r.events⟩
  | .same a b => do
    let left ← a.eval h
    let right ← b.eval left.memory
    guard (Test262.Properties.same left.value right.value)
    return ⟨right.memory,left.events ++ right.events ++ [.same left.value right.value]⟩
  | .own x k => do
    let r ← h.reply x
    guard ((r.object.own k.key).isSome)
    return ⟨h,[.own]⟩
  | .throws n => do
    let d ← n.invoke h
    let .typeError := d.result | none
    return ⟨d.memory,[d.event,.caught]⟩

inductive Step (h : Memory) : Command → Report → Prop where
  | reserve : Step h (.reserve xs) ⟨h.reserve xs,[]⟩
  | define : Step h (.define x defs) ⟨h.register defs,[]⟩
  | set : Initialized h e r → r.memory.save decl x r.value = some t →
      Step h (.set decl x e) ⟨t,r.events⟩
  | same {left right : Answer V} : Observed h a left → Observed left.memory b right → left.value = right.value →
      Step h (.same a b) ⟨right.memory,left.events ++ right.events ++ [.same left.value right.value]⟩
  | own : h.reply x = some r → r.object.own (Projection.key k) = some (.fresh (r.project k)) →
      Step h (.own x k) ⟨h,[.own]⟩
  | throws : Invoked h n ⟨v,.typeError,t⟩ →
      (∃ a x, Memory.iterator a x = some .executing ∧ t = n.receiver.mark a .completed) →
      Step h (.throws n) ⟨t,[.next v .typeError,.caught]⟩

theorem step_sound {h c r} (ok : step h c = some r) : Step h c r := by
  cases c with
  | reserve => cases ok; exact .reserve
  | define => cases ok; exact .define
  | set =>
    rw [step] at ok
    obtain ⟨_,made,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,written,ok⟩ := Defaults.splitBind ok
    cases ok; exact .set (Initial.eval_sound made) written
  | same =>
    rw [step] at ok
    obtain ⟨_,left,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,right,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,same,ok⟩ := Defaults.splitBind ok
    cases ok
    exact .same (Term.eval_sound left) (Term.eval_sound right)
      ((Test262.Properties.same_iff _ _).mp (allowed same))
  | own =>
    rw [step] at ok
    obtain ⟨reply,found,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,_,ok⟩ := Defaults.splitBind ok
    cases ok; exact .own found (reply.read _)
  | throws =>
    rw [step] at ok
    obtain ⟨⟨_,status,_⟩,ran,ok⟩ := Defaults.splitBind ok
    cases status <;> cases ok
    exact .throws (Next.invoked ran) ((Next.invoked ran).error rfl)

def execute (h : Memory) : List Command → Option Report
  | [] => some ⟨h,[]⟩
  | c::cs => do
    let a ← step h c
    let b ← execute a.memory cs
    return ⟨b.memory,a.events ++ b.events⟩

inductive Ran : Memory → List Command → Report → Prop where
  | nil : Ran h [] ⟨h,[]⟩
  | cons : Step h c a → Ran a.memory cs b → Ran h (c::cs) ⟨b.memory,a.events ++ b.events⟩

theorem execute_sound {h cs r} (ok : execute h cs = some r) : Ran h cs r := by
  induction cs generalizing h r with
  | nil => cases ok; exact .nil
  | cons c cs ih =>
    rw [execute] at ok
    obtain ⟨_,did,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,rest,ok⟩ := Defaults.splitBind ok
    cases ok; exact .cons (step_sound did) (ih rest)
end JsProof.Test262.GeneratorMethod
