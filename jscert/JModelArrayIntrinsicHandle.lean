import JModelArrayIntrinsicReceiver
import FlowLinearOptional

/-!
Construct the revocable proxy and expose the handle's two data
properties in their separate bindings. Change the trap arity to three
only after those assignments. Then suppress join on the target.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIntrinsicVM
open Objects Test262
open GeneratorMeta (V key flag)
open Test262.ObjectTag (World link)
open Test262.ObjectTag.TagFlow (Code create create_effect proxy proxy_effect save saved)
open Test262.ArrayIntrinsic (arrayProto Setup)
open Flow.Linear (machine effect sequence fetch require require_iff)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (normal normal_iff)
open Flow (Runs)
open Iteration
variable {h t : World} {i : ObjectId} {A : Type}

theorem after_write {cmd : Code Unit} {next : Unit → Code A}
    {out : Option World} {cont : World → Option (A × World)}
    (store : effect cmd h = out.map receipt)
    (rest : ∀ u, effect (next ()) u = cont u) :
    effect (cmd.bind next) h = (out >>= cont) := by
  rw [sequence,store]
  cases out with
  | none => rfl
  | some t => exact rest t

def select (v : Option V) (k : ObjectId → Code A) : Code A :=
  fetch v fun
    | .object i => k i
    | _ => .blocked "expected an object from a data property"

theorem selected {v : Option V} {k : ObjectId → Code A}
    {cont : V → Option (A × World)}
    (primitive : ∀ d, cont (.primitive d) = none) (symbol : ∀ s, cont (.symbol s) = none)
    (obj : ∀ i, effect (k i) h = cont (.object i)) :
    effect (select v k) h = (v >>= cont) := by
  cases v with
  | none => rfl
  | some value =>
    cases value with
    | primitive d => exact (primitive d).symm
    | symbol s => exact (symbol s).symm
    | object i => exact obj i

def arity (target p : ObjectId) : Code ObjectId :=
  .read fun u =>
    match link u p with
    | .live _ handler =>
      select (Indexed.read u handler (key "get")) fun trap =>
        .write (u.setNode trap (ObjectBox.functionObject 3)) (.done target)
    | _ => .blocked "proxy not live during initialization"

def load (target handle : ObjectId) : Code ObjectId :=
  (save "proxyObj" (.object handle)).bind fun _ =>
  .read fun u => select (Indexed.read u handle (key "proxy")) fun p =>
  (save "proxy" (.object p)).bind fun _ =>
  .read fun z => select (Indexed.read z handle (key "revoke")) fun fn =>
  (save "revoke" (.object fn)).bind fun _ => arity target p

def make : Code ObjectId :=
  (save "revokeOnGet" (flag false) true).bind fun _ =>
  fetch (Arrays.literal (some arrayProto) []) fun a =>
  (create a (.native .array)).bind fun
    | .object target =>
      (save "proxyTarget" (.object target) true).bind fun _ =>
      (proxy target true (some "revoke")).bind fun
        | .object handle => load target handle
        | _ => .blocked "missing revocable proxy handle"
    | _ => .blocked "missing target"

theorem proxy_handle (u : World) (target : ObjectId) :
    ∃ i t, ObjectTag.newProxy u target true (some "revoke") = (.object i,t) := ⟨_,_,rfl⟩

theorem make_effect (h) : effect make h = ArrayIntrinsic.create h := by
  rw [make,ArrayIntrinsic.create]
  apply after_write (saved ..)
  intro t
  rw [Flow.Linear.lookup]
  apply Flow.Linear.continue_eq
  intro a
  rw [sequence,create_effect]
  dsimp only [ObjectTag.allocate,Option.bind_eq_bind,Option.bind_some]
  apply after_write (saved ..)
  intro u
  rw [sequence,proxy_effect]
  obtain ⟨j,w,fresh⟩ := proxy_handle u t.nodes.length
  rw [fresh]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [load]
  apply after_write (saved ..)
  intro x
  rw [effect]
  apply selected (fun _ => rfl) (fun _ => rfl)
  intro p
  apply after_write (saved ..)
  intro y
  rw [effect]
  apply selected (fun _ => rfl) (fun _ => rfl)
  intro f
  apply after_write (saved ..)
  intro z
  rw [arity,effect]
  cases link z p with
  | live =>
    apply selected (fun _ => rfl) (fun _ => rfl)
    intro trap
    rfl
  | _ => rfl

def setup : Code Unit :=
  make.bind fun i =>
  .read fun t =>
    normal (Flow.OrdinaryAccess.set ObjectTag.TagFlow.fire i ArrayJoin.joinKey
      .undef (.object i) t.nodes.length) fun set =>
    require (set = true) (.done ())

theorem setup_iff : Runs machine setup h () t ↔ Setup h t := by
  rw [setup,Flow.Linear.joined,make_effect]
  constructor
  · rintro ⟨j,u,made,run⟩
    obtain ⟨yes,z,set,last⟩ := normal_iff.mp (Flow.Runs.read_iff.mp run)
    obtain ⟨rfl,done⟩ := require_iff.mp last
    cases done
    exact ⟨j,u,made,Objects.set_iff.mpr
      ((Flow.OrdinaryAccess.set_iff ObjectTag.TagFlow.dispatch ..).mp set)⟩
  · rintro ⟨j,u,made,set⟩
    exact ⟨j,u,made,Flow.Runs.read_iff.mpr (normal_iff.mpr
      ⟨true,t,(Flow.OrdinaryAccess.set_iff ObjectTag.TagFlow.dispatch ..).mpr
        (Objects.set_iff.mp set),require_iff.mpr ⟨rfl,.done⟩⟩)⟩

end JsProof.JSCert.Registered.ArrayIntrinsicVM
