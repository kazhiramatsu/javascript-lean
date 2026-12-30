import Test262SmGeneratorObjectsRealm

/-!
Separate unavailable close.call from the four generator methods invoked with an incompatible receiver. The proof covers all argument values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorObjects
open Objects
open Values (Text Number Datum)
open GeneratorMeta

def methods (n k : Nat) := (activation (defined (second n) k) (frame k) (.object 19)).2
def literal (h : World) := (h.fresh .plain {prototype := some objectProto}).2
def ordinary (h : World) := (h.ordinary "").2

theorem methods_started (n k : Nat) :
    (second n).generator "g" (code k) = (20,defined (second n) k) ∧
    (defined (second n) k).apply 20 none [] = some (.object 21,methods n k) ∧
    (methods n k).validator (.object 21) = some (.start (frame k)) ∧
    (methods n k).literal none = some (.object 22,literal (methods n k)) ∧
    (literal (methods n k)).ordinary "" = (24,ordinary (literal (methods n k))) ∧
    (ordinary (literal (methods n k))).data 20 (key "prototype") = some (.object 19) ∧
    (ordinary (literal (methods n k))).role 20 = .generator (code k) ∧
    (ordinary (literal (methods n k))).role 19 = .instanceProto ∧
    (ordinary (literal (methods n k))).role 24 = .ordinary :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Lookup (h : World) (m : Method) :=
  Get noAccess h.heap 21 (key m.name) (.object 21) 12 (.normal (.object m.id),h.heap) ∧
  h.role m.id = .request m ∧
  Get noAccess h.heap m.id (key "length") (.object m.id) 12 (.normal (num 1),h.heap) ∧
  Get noAccess h.heap m.id (key "call") (.object m.id) 12 (.normal (.object 12),h.heap) ∧
  h.role 12 = .builtIn

-- Each rejected request allocates a fresh exception. Neither the caught
-- exception nor its thunk escapes assert.throws, so project those temporary
-- allocations out between invocations. In particular no frame is advanced.
def Rejection (h : World) (v : V) (m : Method) (arg : Option Datum) :=
  Lookup h m ∧ h.validator v = none ∧
  ∃ e, h.receiverError m v arg = some e ∧ e.reason = .invalidReceiver m v arg ∧
    h.heap.node e.error = none ∧
    (∀ i o, h.heap.node i = some o → e.final.heap.node i = some o ∧ e.final.role i = h.role i) ∧
    e.final.vars = h.vars

theorem rejected {h : World} {v m} (lookup : Lookup h m) (bad : h.validator v = none)
    (arg : Option Datum) : Rejection h v m arg := by
  let why := Reason.invalidReceiver m v arg
  refine ⟨lookup,bad,failAt h why,bad_receiver.mpr ⟨bad,rfl⟩,rfl,fresh_error _ _,?_,rfl⟩
  intro i o present
  refine ⟨Heap.allocate_preserves present {},fresh_other h .partialObject {} ?_⟩
  intro same
  rw [same] at present
  have old : h.heap.node (h.fresh .partialObject {}).1 = none := Heap.allocate_fresh h.heap {}
  rw [old] at present
  cases present

theorem no_error_on_start (h : World) {i fr} (s : h.validator (.object i) = some (.start fr))
    (m : Method) (arg) : h.receiverError m (.object i) arg = none := by
  rw [World.receiverError,s]
  rfl

def NoClose (h : World) :=
  Get noAccess h.heap 21 (key "close") (.object 21) 12 (.normal .undef,h.heap) ∧
  Lineage.coerce tagging.realm h.heap .undef = some (.typeError,h.heap)

def Ready (h : World) (k : Nat) :=
  h.validator (.object 21) = some (.start (frame k)) ∧
  (∀ m, Lookup h m) ∧ NoClose h

theorem noClose_at (h : World) (miss : search h.heap 21 (key "close") 12 = some none) : NoClose h :=
  ⟨⟨none,search_iff.mpr miss,.absent⟩,rfl⟩

theorem lookup_at (h : World) (m : Method)
    (get : h.data 21 (key m.name) = some (.object m.id)) (role : h.role m.id = .request m)
    (len : h.data m.id (key "length") = some (num 1))
    (call : h.data m.id (key "call") = some (.object 12))
    (builtin : h.role 12 = .builtIn) : Lookup h m :=
  ⟨data_get get _,role,data_get len _,data_get call _,builtin⟩

-- Normalize consecutive allocations once before projecting different
-- prototype walks. Both code bodies remain opaque until a valid resume.
def snapshot (n k : Nat) : World :=
  let a : Object := {properties := [hidden "length" (num 0) true false]}
  let x : Object := {prototype := some 13}
  {base with
    heap := ⟨base.heap.nodes ++ [prototypeObject,generatorObject 13 "g" (code n),
      x,a,a,x,prototypeObject,generatorObject 19 "g" (code k),{prototype := some 19}],()⟩
    slots := [(21,.iterator (.start (frame k))),(20,.generator (code k)),(19,.instanceProto),
      (18,.iterator (.start (frame n))),(17,.names),(16,.names),(15,.iterator (.start (frame n))),
      (14,.generator (code n)),(13,.instanceProto)] ++ base.slots}

theorem layout (n k : Nat) : methods n k = snapshot n k := rfl

theorem ready (n k : Nat) :
    Ready (methods n k) k ∧ Ready (literal (methods n k)) k ∧
    Ready (ordinary (literal (methods n k))) k := by
  rw [layout]
  refine ⟨⟨rfl,?_,noClose_at _ rfl⟩,⟨rfl,?_,noClose_at _ rfl⟩,⟨rfl,?_,noClose_at _ rfl⟩⟩
  all_goals
    intro m
    cases m <;> exact lookup_at _ _ rfl rfl rfl rfl rfl

structure Args where
  next : Datum
  leave : Datum
  raise : Datum
  deriving Lean.ToExpr, Repr

def Row (h : World) (v : V) (args : Args) :=
  Rejection h v .next none ∧ Rejection h v .next (some args.next) ∧
  Rejection h v .leave (some args.leave) ∧ Rejection h v .raise (some args.raise) ∧
  NoClose h

theorem row {h : World} {k v} (well : Ready h k) (invalid : h.validator v = none)
    (args : Args) : Row h v args :=
  ⟨rejected (well.2.1 _) invalid _,rejected (well.2.1 _) invalid _,
   rejected (well.2.1 _) invalid _,rejected (well.2.1 _) invalid _,well.2.2⟩

def Matrix (n k : Nat) (d : Datum) (args : Args) :=
  let h := methods n k
  let t := literal h
  let u := ordinary t
  Row h (.primitive d) args ∧ Row t (.object 22) args ∧ Row u (.object 24) args ∧
  Row u (.object 20) args ∧ Row u (.object 19) args

theorem rejected_all (n k : Nat) (d : Datum) (args : Args) : Matrix n k d args := by
  obtain ⟨h,t,u⟩ := ready n k
  exact ⟨row h rfl args,row t rfl args,row u rfl args,row u rfl args,row u rfl args⟩

end JsProof.Test262.SmGeneratorObjects
