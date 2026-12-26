import Test262Class
import Test262ClassPropertyRead

/- A successful source check gives an ordered history of ordinary
   observations, data-property reads and destructive verifyProperty calls.
   Each successful helper call establishes its actual heap transition. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithProperties
open Values Objects

def Reference.read (r : Reference) (h : Store) : Option Objects.Value := do
  let i ← r.target.id h
  let k ← nameKey r.name
  let some hit ← search h i k h.nodes.length | none
  let .data v .. := hit.descriptor | none
  return v

def Reference.Reads (r : Reference) (h : Store) (v : Objects.Value) : Prop :=
  ∃ i k, r.target.id h = some i ∧ nameKey r.name = some k ∧
    ∀ call, Get call h i k (.object i) h.nodes.length (.normal v,h)

private theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

theorem Reference.reads {r : Reference} {h : Store} {v : Objects.Value}
    (ok : r.read h = some v) : r.Reads h v := by
  unfold read at ok
  obtain ⟨i,found,ok⟩ := splitBind ok
  obtain ⟨k,key,ok⟩ := splitBind ok
  obtain ⟨hit,path,ok⟩ := splitBind ok
  cases hit with
  | none => cases ok
  | some entry =>
    obtain ⟨owner,descriptor⟩ := entry
    cases descriptor with
    | accessor => cases ok
    | data x w e c =>
      have value : x = v := Option.some.inj ok
      subst v
      exact ⟨i,k,found,key,fun _ => ⟨_,search_iff.mpr path,.data⟩⟩

def Right.eval (h : Store) : Right → Option Objects.Value
  | .literal v => some (.primitive v)
  | .read r => r.read h

def Right.Yields (h : Store) (v : Objects.Value) : Right → Prop
  | .literal x => .primitive x = v
  | .read r => r.Reads h v

theorem Right.yields {r : Right} {h : Store} {v : Objects.Value}
    (ok : r.eval h = some v) : r.Yields h v := by
  cases r with
  | literal => exact Option.some.inj ok
  | read => exact Reference.reads ok

-- Assignment is restricted to an existing writable own data property.
-- It cannot invoke a setter or fail differently across script modes.
def Reference.write (r : Reference) (v : Datum) (h : Store) : Option Store := do
  let i ← r.target.id h
  let k ← nameKey r.name
  let o ← h.node i
  let .data _ true e c ← o.own k | none
  return h.setNode i (o.put k (.data (.primitive v) true e c))

def Reference.Writes (r : Reference) (v : Datum) (h after : Store) : Prop :=
  ∃ i k, r.target.id h = some i ∧ nameKey r.name = some k ∧ after.extra = h.extra ∧
    ∀ call, Objects.Set call h i k (.primitive v) (.object i) 1 (.normal true,after) ∧
      Get call after i k (.object i) 1 (.normal (.primitive v),after)

theorem Reference.writes {r : Reference} {v : Datum} {h next : Store}
    (ok : r.write v h = some next) : r.Writes v h next := by
  unfold write at ok
  obtain ⟨i,found,ok⟩ := splitBind ok
  obtain ⟨k,key,ok⟩ := splitBind ok
  obtain ⟨o,node,ok⟩ := splitBind ok
  obtain ⟨entry,own,ok⟩ := splitBind ok
  cases entry with
  | accessor => cases ok
  | data old w e c =>
    cases w with
    | false => cases ok
    | true =>
      have result : h.setNode i (o.put k (.data (.primitive v) true e c)) = next :=
        Option.some.inj ok
      subst next
      exact ⟨i,k,found,key,rfl,fun _ =>
        ⟨⟨_,.own node own,.data (.replace node own)⟩,
         ⟨_,.own (Heap.node_setNode node _) (o.own_put _ _),.data⟩⟩⟩

inductive Executes (f : Apply) (h : Store) : Step → Store → Prop
  | standard {s o next} : observe f h s = some (o,next) → Passed o →
      Executes f h (.standard s) next
  | same {left : Reference} {right : Right} {v : Objects.Value} :
      left.Reads h v → right.Yields h v → Executes f h (.same left right) h
  | write {left : Reference} {v next} : left.Writes v h next → Executes f h (.write left v) next
  | probe {r next} : Verified r h next → Executes f h (.probe r) next

def advance (f : Apply) (h : Store) : Step → Option Store
  | .standard s => do
    let (o,next) ← observe f h s
    if o.accepts then some next else none
  | .same left right => do
    let x ← left.read h
    let y ← right.eval h
    if Properties.same x y then some h else none
  | .probe r => verify r h
  | .write r v => r.write v h

private theorem ifSome {A : Type} {b : Bool} {x y : A}
    (ok : (if b then some x else none) = some y) : b = true ∧ x = y := by
  cases b with
  | false => cases ok
  | true => exact ⟨rfl,Option.some.inj ok⟩

theorem advance_sound {f : Apply} {h next : Store} {s : Step}
    (ok : advance f h s = some next) : Executes f h s next := by
  cases s with
  | probe r => exact .probe (verify_sound ok)
  | write r v => exact .write (Reference.writes ok)
  | standard s =>
    rw [advance] at ok
    obtain ⟨⟨o,after⟩,seen,ok⟩ := splitBind ok
    obtain ⟨passed,rfl⟩ := ifSome ok
    exact .standard seen ((Observation.accepts_iff _).mp passed)
  | same left right =>
    rw [advance] at ok
    obtain ⟨x,hx,ok⟩ := splitBind ok
    obtain ⟨y,hy,ok⟩ := splitBind ok
    obtain ⟨equal,rfl⟩ := ifSome ok
    have eq := (Properties.same_iff _ _).mp equal
    subst y
    exact .same (Reference.reads hx) (Right.yields hy)

inductive Completes (f : Apply) : Store → List Step → Store → Prop
  | done {h} : Completes f h [] h
  | step {h s next rest final} :
    Executes f h s next → Completes f next rest final → Completes f h (s::rest) final

def execute (f : Apply) (h : Store) : List Step → Option Store
  | [] => some h
  | s::ss => do
    let next ← advance f h s
    execute f next ss

theorem execute_sound {f : Apply} {h final : Store} {ss : List Step}
    (ok : execute f h ss = some final) : Completes f h ss final := by
  induction ss generalizing h with
  | nil => cases Option.some.inj ok; exact .done
  | cons s ss ih =>
    rw [execute] at ok
    obtain ⟨next,first,rest⟩ := splitBind ok
    exact .step (advance_sound first) (ih rest)

def Script.run (p : Script) (fuel : Nat) : Option Store := do
  let (.normal _,h) ← declarations (applyCode fuel) empty p.classes | none
  execute (applyCode fuel) h p.statements

def Script.success (p : Script) (fuel : Nat) : Prop :=
  ∃ h final, declarations (applyCode fuel) empty p.classes = some (.normal (),h) ∧
    Completes (applyCode fuel) h p.statements final

theorem Script.run_sound {p : Script} {fuel : Nat} (ok : (p.run fuel).isSome = true) :
    p.success fuel := by
  cases init : declarations (applyCode fuel) empty p.classes with
  | none => simp only [run,init] at ok; cases ok
  | some pair =>
    obtain ⟨c,h⟩ := pair
    cases c with
    | typeError | throwValue => simp only [run,init] at ok; cases ok
    | normal u =>
      cases u
      simp only [run,init,Option.bind_eq_bind,Option.bind_some] at ok
      cases tail : execute (applyCode fuel) h p.statements with
      | none => rw [tail] at ok; cases ok
      | some final => exact ⟨h,final,init,execute_sound tail⟩

def Script.check (p : Script) := (p.run 12).isSome

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.statements ≠ [] ∧ ∃ fuel, p.success fuel

theorem pass {src header body : String} {ts : Tokens} {p : Script}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (nonempty : p.statements ≠ []) (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,nonempty,12,Script.run_sound ok⟩

end JsProof.Test262.Classes.WithProperties
