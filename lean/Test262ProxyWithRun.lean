import Test262ProxyWithRead
import Test262ProxyWithBinding

/-!
Script assertions, the compareArray projection and destructive
verifyProperty probes. Every statement must complete normally at the
outer level. Exceptions must be caught at the requested site.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def inspect : Inspect → Eval V
  | .atom a => value [] false a
  | .field x k => do
    let i ← inspectWorld fun s => s.idOf x
    get i (key k)
  | .absent x k => do
    let i ← inspectWorld fun s => s.idOf x
    let o ← inspectWorld fun s => s.ordinary i
    need (o.own k).isNone
    return .undef

def verify (s : World) (x : String) (k : Key) (d : Fields) : Option World := do
  guard (decide (s.helper = .property))
  let i ← s.idOf x
  let o ← s.ordinary i
  guard (o.prototype == some 0)
  let .data old w e c ← o.own k | none
  guard (decide (d = FieldsRead old w e c))
  let trial ← GeneratorMeta.writeCheck s.heap i k old w
  let final ← GeneratorMeta.deleteCheck trial i k c
  return ({s with heap := final} : World).emit (.descriptor k old)
where
  FieldsRead (v : V) (w e c : Bool) : Fields :=
    Objects.Properties.Fields.full (.data v w e c)

def compareLog (x : String) (expected : List Text) : Eval Unit := do
  let s ← readWorld
  need (decide (s.helper = .logging))
  let actual ← demand (find (← demand (s.idOf x)) s.logs)
  need (decide (actual = expected))
  event (.compare actual)

def command : Command → Eval Unit
  | .declare xs v => alter fun s => s.declare xs v
  | .assign x a => do
    let v ← value [] false a
    alter fun s => s.assign x v
  | .revoke x => alter fun s => s.revoke x
  | .block b => block b
  | .raises k b => catches k (block b)
  | .define x k d => alter fun s => s.define x k d
  | .install x nested g => alter fun s => s.install x nested g
  | .mask x v => alter fun s => s.mask x v
  | .changeMask x k v => alter fun s => s.changeMask x k v
  | .prevent x => alter fun s => s.prevent x
  | .same a b => do same (← inspect a) (← value [] false b)
  | .compare x vs => compareLog x vs
  | .verify x k d => alter fun s => verify s x k d

def Command.scope : Command → Bool
  | .block _ | .raises .. => true
  | _ => false

def execute : World → List Command → Option World
  | s,[] => some s
  | s,c::cs => do
    let (.normal (),t) ← (command c).run s | none
    execute t cs

inductive Step (s : World) (c : Command) (t : World) : Prop where
  | done : (command c).run s = some (.normal (),t) → Step s c t

inductive Ran : World → List Command → World → Prop where
  | done : Ran s [] s
  | more : Step s c t → Ran t cs u → Ran s (c::cs) u

theorem execute_iff {s cs out} : execute s cs = some out ↔ Ran s cs out := by
  constructor
  · intro hit
    induction cs generalizing s with
    | nil => cases hit; exact .done
    | cons c cs ih =>
      rw [execute] at hit
      obtain ⟨⟨r,t⟩,completed,hit⟩ := unpack hit
      cases r with
      | abrupt => cases hit
      | normal v => cases v; exact .more (.done completed) (ih hit)
  · intro ran
    induction ran with
    | done => rfl
    | more head _ ih =>
      cases head with
      | done completed => rw [execute]; exact repack completed ih

theorem Ran.unique {s cs a b} (left : Ran s cs a) (right : Ran s cs b) :
    a = b := Option.some.inj ((execute_iff.mpr left).symm.trans (execute_iff.mpr right))

theorem caught_site {s k b t} : Step s (.raises k b) t ↔
    ∃ why u, (block b).run s = some (.abrupt why,u) ∧
      why.kind = k ∧ t = u.emit (.caught why) := by
  constructor
  · rintro ⟨hit⟩
    exact catches_iff.mp hit
  · intro hit
    exact .done (catches_iff.mpr hit)
end JsProof.Test262.ProxyWith
