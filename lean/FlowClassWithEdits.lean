import FlowClassWithDeclare

/-! Preserve identity through descriptor edits, prevention, getter
    installation, and direct or nested writes to the unscopables map. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

open Flow.Linear.Gate (found allow value)

def define (x : String) (k : Key) (d : Objects.Properties.Fields) : Code Unit :=
  .read fun s => fetch (s.idOf x) fun i => fetch (s.ordinary i) fun o =>
  fetch (Objects.Properties.validate o.extensible (o.own k) d) fun next =>
  .write (s.replace i (o.put k next)) (.done ())

theorem define_effect (x k d s) :
    effect (define x k d) s = (s.define x k d).map receipt := by
  rw [define,effect,World.define]
  repeat (apply found; intro)
  rfl

def prevent (x : String) : Code Unit :=
  .read fun s => fetch (s.idOf x) fun i => fetch (s.ordinary i) fun o =>
  .write (s.replace i {o with extensible := false}) (.done ())

theorem prevent_effect (x s) :
    effect (prevent x) s = (s.prevent x).map receipt := by
  rw [prevent,effect,World.prevent]
  repeat (apply found; intro)
  rfl

def install (x : String) (nest : Option Key) (g : Getter) : Code Unit :=
  .read fun s => fetch (s.idOf x) fun owner =>
  match nest with
  | none => installGetter owner unscopables [] g false
  | some k => fetch (s.nested owner) fun child => installGetter child k [] g false

theorem install_effect (x nest g s) :
    effect (install x nest g) s = (s.install x nest g).map receipt := by
  rw [install.eq_def,effect,World.install.eq_def]
  apply found
  intro owner
  cases nest with
  | none => exact getter_effect ..
  | some k =>
    apply found
    intro child
    exact getter_effect ..

def put (i : ObjectId) (k : Key) (v : V) : Code Unit :=
  .read fun s => fetch (s.ordinary i) fun o =>
  insist (o.prototype == some 0) <|
  match o.own k with
  | none => insist o.extensible (.write (s.replace i (o.put k (.fresh v))) (.done ()))
  | some (.data _ true e c) =>
    .write (s.replace i (o.put k (.data v true e c))) (.done ())
  | _ => .blocked "unsupported mask write"

theorem put_effect (i k v s) : effect (put i k v) s = (s.writePlain i k v).map receipt := by
  rw [put,effect,World.writePlain]
  apply found
  intro o
  apply allow
  intro _
  cases o.own k with
  | none =>
    apply allow
    intro _
    rfl
  | some d =>
    cases d with
    | data _ w => cases w <;> rfl
    | accessor => rfl

def mask (x : String) (init : Init) : Code Unit :=
  .read fun s => fetch (s.idOf x) fun owner =>
  (initial init).bind (put owner unscopables)

theorem mask_effect (x init s) : effect (mask x init) s = (s.mask x init).map receipt := by
  rw [mask,effect,World.mask]
  apply found
  intro owner
  apply Flow.Linear.Gate.value (initial_effect init s)
  intro v t
  exact put_effect ..

def changeMask (x k : String) (a : Atom) : Code Unit :=
  .read fun s => fetch (s.idOf x) fun owner => fetch (s.nested owner) fun child =>
  (raw [] a).bind (put child (key k))

theorem change_effect (x k a s) :
    effect (changeMask x k a) s = (s.changeMask x k a).map receipt := by
  rw [changeMask,effect,World.changeMask]
  apply found
  intro owner
  apply found
  intro child
  apply Flow.Linear.Gate.value (raw_effect [] a s)
  intro v t
  exact put_effect ..

end JsProof.Test262.ProxyWith.ScopeFlow
