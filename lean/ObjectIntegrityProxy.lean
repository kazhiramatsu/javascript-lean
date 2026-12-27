import ObjectIntegrityOrdinary
import ObjectProxyDispatch

/-! Integrity operations on revocable proxies with ordinary targets.
ECMA-262 (2025) §§10.5.3, 10.5.4 and 10.5.6. Each trap is looked up
afresh and validated against the target after that trap returns. -/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.Integrity.Proxy

open Properties

/-- Trap arguments are the post-lookup heap, trap, thisArg, target,
then any arguments specific to that internal method. Callbacks include
FromPropertyDescriptor (for defineProperty) and ToBoolean. -/
structure Hooks (S : Type) where
  base : Proxies.Hooks S
  prevent : Heap S → ObjectId → ObjectId → ObjectId → Outcome S Bool
  extensible : Heap S → ObjectId → ObjectId → ObjectId → Outcome S Bool
  define : Heap S → ObjectId → ObjectId → ObjectId → Key → Fields → Outcome S Bool

variable {S : Type}

/-- A false return does not query the target again. -/
def finishPrevent (target : ObjectId) (out : Outcome S Bool) : Option (Outcome S Bool) :=
  out.bind fun ok h => do
    if !ok then return (.normal false,h)
    let obj ← h.node target
    Proxies.checked (!obj.extensible) h true

def prevent (hooks : Hooks S) : Proxies.Direct S Bool :=
  Proxies.dispatch hooks.base .preventExtensions ordinary.prevent
    (fun h f handler target => finishPrevent target (hooks.prevent h f handler target))

def extensible (hooks : Hooks S) : Proxies.Direct S Bool :=
  Proxies.dispatch hooks.base .isExtensible ordinary.extensible
    (fun h f handler target => Proxies.validate target (hooks.extensible h f handler target)
      (fun o claim => o.extensible == claim))

/-- Invariants of Proxy [[DefineOwnProperty]] on an ordinary target.
An affirmative claim must be compatible with the post-trap descriptor.
Setting configurable or writable to false can require the change to
have already happened on the target. -/
def honorsDefine (o : Object) (k : Key) (fields : Fields) : Bool :=
  match o.own k with
  | none => fields.valid && o.extensible && fields.configurable != some false
  | some d =>
    (!d.configurable || fields.configurable != some false) &&
    (match d with
     | .data _ true _ false => fields.writable != some false
     | _ => true) &&
    (Properties.validate o.extensible (some d) fields).isSome

def finishDefine (target : ObjectId) (k : Key) (fields : Fields) (out : Outcome S Bool) :
    Option (Outcome S Bool) :=
  out.bind fun ok h => do
    if !ok then return (.normal false,h)
    let obj ← h.node target
    Proxies.checked (honorsDefine obj k fields) h true

def define (hooks : Hooks S) (h : Heap S) (i : ObjectId) (k : Key) (fields : Fields) :
    Option (Outcome S Bool) :=
  Proxies.dispatch hooks.base .define
    (fun t target => ordinary.define t target k fields)
    (fun t f handler target => finishDefine target k fields
      (hooks.define t f handler target k fields)) h i

def ops (hooks : Hooks S) : Ops S where
  prevent := prevent hooks
  extensible := extensible hooks
  keys := Proxies.keys hooks.base
  own := Proxies.own hooks.base
  define := define hooks

variable {h t u : Heap S} {i target handler f : ObjectId} {hooks : Hooks S} {o : Object}
  {k : Key} {fields : Fields} {d : Descriptor}

theorem revoked (off : hooks.base.link h i = .revoked) (level : Level) :
    run (ops hooks) h i (.set level) = some (.typeError,h) ∧
    run (ops hooks) h i (.check level) = some (.typeError,h) := by
  constructor
  · rw [run,beginTask]
    dsimp only [ops,prevent]
    rw [Proxies.revoked off]
    rfl
  · rw [run,beginTask]
    dsimp only [ops,extensible]
    rw [Proxies.revoked off]
    rfl

theorem prevented (live : hooks.base.link h i = .live target handler)
    (base : hooks.base.link h target = .ordinary)
    (trap : hooks.base.lookup h handler .preventExtensions = (.normal (some f),t))
    (yes : hooks.prevent t f handler target = (.normal true,u))
    (hit : u.node target = some o) :
    prevent hooks h i = Proxies.checked (!o.extensible) u true := by
  rw [prevent,Proxies.trapped_after_lookup live base trap,yes,finishPrevent]
  change ((u.node target).bind _) = _
  rw [hit]
  rfl

theorem refusal (live : hooks.base.link h i = .live target handler)
    (base : hooks.base.link h target = .ordinary)
    (trap : hooks.base.lookup h handler .preventExtensions = (.normal (some f),t))
    (no : hooks.prevent t f handler target = (.normal false,u)) (level : Level) :
    apply (ops hooks) h (.object i) (.set level) = some (.typeError,u) := by
  apply (prevention_failed (ops := ops hooks) (h := h) (i := i) (t := u) _ level).2
  change prevent hooks h i = _
  rw [prevent,Proxies.trapped_after_lookup live base trap,no]
  rfl

theorem extension_claim {claim : Bool} (live : hooks.base.link h i = .live target handler)
    (base : hooks.base.link h target = .ordinary)
    (trap : hooks.base.lookup h handler .isExtensible = (.normal (some f),t))
    (reported : hooks.extensible t f handler target = (.normal claim,u))
    (hit : u.node target = some o) :
    extensible hooks h i = Proxies.checked (o.extensible == claim) u claim := by
  rw [extensible,Proxies.trapped_after_lookup live base trap,reported,Proxies.validate_normal hit]

theorem define_claim (live : hooks.base.link h i = .live target handler)
    (base : hooks.base.link h target = .ordinary)
    (trap : hooks.base.lookup h handler .define = (.normal (some f),t))
    (reported : hooks.define t f handler target k fields = (.normal true,u))
    (hit : u.node target = some o) :
    define hooks h i k fields = Proxies.checked (honorsDefine o k fields) u true := by
  rw [define,Proxies.trapped_after_lookup live base trap,reported,finishDefine]
  change ((u.node target).bind _) = _
  rw [hit]
  rfl

theorem omitted (gone : o.own k = none) (lock : fields.configurable = some false) :
    honorsDefine o k fields = false := by
  rw [honorsDefine,gone,lock]
  cases o.extensible <;> cases fields.valid <;> rfl

theorem still_configurable (hit : o.own k = some d) (openFlag : d.configurable = true)
    (lock : fields.configurable = some false) : honorsDefine o k fields = false := by
  rw [honorsDefine,hit]
  dsimp only
  rw [openFlag,lock]
  rfl

theorem still_writable {v : Value} {e : Bool} (hit : o.own k = some (.data v true e false))
    (lock : fields.writable = some false) : honorsDefine o k fields = false := by
  rw [honorsDefine,hit,lock]
  rfl

theorem fixed_honored (hit : o.own k = some d) (locked : d.configurable = false) :
    honorsDefine o k fixed = true := by
  have ok : fixed.merge d = restrict .sealed d := (patch_merge .sealed d).2
  have success : Properties.validate o.extensible (some d) fixed = some (restrict .sealed d) :=
    validate_iff.mpr ⟨(patch_merge .sealed d).1,by dsimp only; rw [ok]; exact ⟨permitted .sealed d,rfl⟩⟩
  rw [honorsDefine,hit]
  dsimp only
  rw [success,locked]
  cases d with
  | data x w e c => cases w <;> cases c <;> rfl
  | accessor => rfl

end JsProof.Objects.Integrity.Proxy
