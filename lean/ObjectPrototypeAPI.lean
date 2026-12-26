import ObjectProxyAssign
import ObjectPrototype

/-! ECMA-262 (2025) §§10.5.2, 20.1.2.23 and 28.1.13. Prototype
mutations on ordinary graphs and proxies with ordinary targets.
The Annex B __proto__ setter is an explicit optional realm operation.
Assign uses it only when a lookup selects that actual setter. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Prototypes
open Proxies
variable {S : Type}

def encode : Option ObjectId → Value
  | none => .primitive .null
  | some id => .object id

def decode : Value → Option (Option ObjectId)
  | .primitive .null => some none
  | .object id => some (some id)
  | _ => none

def finishTrap (target : ObjectId) (proto : Option ObjectId) (out : Outcome S Bool) :
    Option (Outcome S Bool) :=
  out.bind fun success after =>
    if success then do
      let o ← after.node target
      checked (o.extensible || decide (proto = o.prototype)) after true
    else some (.normal false,after)

-- Prototype chains containing exotic objects are beyond the ordinary
-- cycle checker. Reject a known proxy at the head of an ordinary walk.
def direct (hooks : Hooks S) (proto : Option ObjectId) : Direct S Bool := fun h i =>
  match proto with
  | none => Prototypes.set h i none
  | some id =>
    match hooks.link h id with
    | .ordinary => Prototypes.set h i (some id)
    | _ => none

def internalSet (hooks : Hooks S) (h : Heap S) (i : ObjectId) (proto : Option ObjectId) :
    Option (Outcome S Bool) :=
  dispatch hooks .setPrototype (direct hooks proto)
    (fun state f handler target =>
      finishTrap target proto (hooks.setPrototype state f handler target proto)) h i

def reflect (hooks : Hooks S) (h : Heap S) (target proposal : Value) : Option (Outcome S Bool) :=
  match target, decode proposal with
  | .object i, some proto => internalSet hooks h i proto
  | _, _ => some (.typeError,h)

def objectSet (hooks : Hooks S) (h : Heap S) (target proposal : Value) : Option (Outcome S Value) :=
  match target, decode proposal with
  | .primitive .undef, _ | .primitive .null, _ | _, none => some (.typeError,h)
  | .object i, some proto => (internalSet hooks h i proto).map (strictResult target)
  | _, _ => some (.normal target,h)

def legacySetter (hooks : Hooks S) (h : Heap S) (target proposal : Value) :
    Option (Outcome S Value) :=
  match target, decode proposal with
  | .primitive .undef, _ | .primitive .null, _ => some (.typeError,h)
  | .object i, some proto => (internalSet hooks h i proto).map (strictResult .undef)
  | _, _ => some (.normal .undef,h)

def legacyKey : Key := .string [95,95,112,114,111,116,111,95,95]

variable {h h' after : Heap S} {hooks : Hooks S} {i t handler f : ObjectId}
  {p : Option ObjectId} {o : Object} {b : Bool} {r : Outcome S Bool}

theorem decode_encode (p : Option ObjectId) : decode (encode p) = some p := by
  cases p <;> rfl

theorem ordinary (h : Heap S) (i : ObjectId) (p : Option ObjectId) :
    internalSet inert h i p = Prototypes.set h i p := by
  cases p <;> rfl

theorem reflect_result (ok : internalSet hooks h i p = some r) :
    reflect hooks h (.object i) (encode p) = some r := by
  simp only [reflect,decode_encode,ok]

theorem object_result (ok : internalSet hooks h i p = some r) :
    objectSet hooks h (.object i) (encode p) = some (strictResult (.object i) r) := by
  simp only [objectSet,decode_encode,ok,Option.map_some]

theorem legacy_result (ok : internalSet hooks h i p = some r) :
    legacySetter hooks h (.object i) (encode p) = some (strictResult .undef r) := by
  simp only [legacySetter,decode_encode,ok,Option.map_some]

theorem refusal (ok : internalSet hooks h i p = some (.normal false,after)) :
    reflect hooks h (.object i) (encode p) = some (.normal false,after) ∧
    objectSet hooks h (.object i) (encode p) = some (.typeError,after) ∧
    legacySetter hooks h (.object i) (encode p) = some (.typeError,after) :=
  ⟨reflect_result ok,object_result ok,legacy_result ok⟩

theorem finish_closed (node : after.node t = some o) (closed : o.extensible = false)
    (different : p ≠ o.prototype) :
    finishTrap t p (.normal true,after) = some (.typeError,after) := by
  simp only [finishTrap,Outcome.bind,ite_true,node]
  change checked (o.extensible || decide (p = o.prototype)) after true = _
  simp only [checked,closed,Bool.false_or,decide_eq_true_eq,ite_eq_right different]

theorem proxy_closed (proxy : hooks.link h i = .live t handler) (base : hooks.link h t = .ordinary)
    (chosen : hooks.lookup h handler .setPrototype = (.normal (some f),h'))
    (reported : hooks.setPrototype h' f handler t p = (.normal true,after))
    (node : after.node t = some o) (closed : o.extensible = false) (different : p ≠ o.prototype) :
    internalSet hooks h i p = some (.typeError,after) := by
  rw [internalSet,trapped_after_lookup proxy base chosen,reported,finish_closed node closed different]

def assigned : Bool → Completion Bool
  | true => .normal true
  | false => .typeError

-- The same setter lookup can follow earlier assignments and inherited
-- data. In the controlled legacy realm it calls the prototype operation.
theorem copy_legacy {source owner setter : ObjectId} {getter : Option ObjectId}
    {e c : Bool} {entry : Descriptor} {call : Calls S}
    (node : h.node source = some o) (present : o.own legacyKey = some entry)
    (visible : entry.enumerable = true)
    (read : Get call h source legacyKey (.object source) h.nodes.length (.normal (encode p),h'))
    (found : Search h' i legacyKey h'.nodes.length
      (some ⟨owner,.accessor getter (some setter) e c⟩))
    (invoked : legacySetter inert h' (.object i) (encode p) =
      some (call setter (.object i) [encode p] h'))
    (changed : Prototypes.set h' i p = some (.normal b,after))
    (box : Assign.Boxing S) :
    (Assign.copyKey i source legacyKey).run (Assign.ordinary call box) h =
      some ⟨Assign.strict (assigned b),after,
        [.own source legacyKey (.normal (some entry)),.read source legacyKey (.normal (encode p)),
         .write i legacyKey (encode p) (assigned b)]⟩ := by
  have eq := Option.some.inj (invoked.symm.trans (legacy_result ((ordinary h' i p).trans changed)))
  apply Assign.ordinary_write node present visible read _ box
  refine ⟨_,found,?_⟩
  have action : Write call h' legacyKey (encode p) (.object i)
      (some (.accessor getter (some setter) e c))
      (Outcome.map (fun _ => true) (call setter (.object i) [encode p] h')) := .setter
  rw [eq] at action
  cases b <;> exact action

end JsProof.Objects.Prototypes
