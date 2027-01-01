import FlowProxyKeyRules
/-!
The lookup and trap may both change the world. In particular the target
facts for a read or write refer to the world after the call. The target
facts for a descriptor report precede the field conversions. These
equivalences include abrupt completions and the entire final world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects (Object Descriptor)
open Objects.Properties (Fields)
open Objects.Proxies (honorsRead honorsWrite honorsOwn)
open Objects.Integrity.Proxy (honorsDefine)

variable {sys : Machine} {m : Module} {s u t z a : World}
  {i f handler target fields n : Nat} {o : Object} {x v recv verdict : Val}
  {k : Key} {strict e : Bool} {out : Reply} {d : Fields}

theorem through_trap {A : Type} {name : Key}
    {direct : Nat → Action A} {trapped : Nat → Nat → Nat → Action A} {exit : Exit A}
    (path : Runs sys (route m name (i+1) i) s (.ok (.trap f handler target)) u) :
    Runs sys (through m i name direct trapped) s exit z ↔
      Runs sys (trapped f handler target) u exit z := by
  unfold through
  exact after_ok path

theorem read_iff
    (path : Runs sys (route m (key "get") (i+1) i) s (.ok (.trap f handler target)) u)
    (call : Runs sys (trap f handler target [keyValue k,recv]) u (.ok v) t)
    (base : Target m t.heap target o) :
    Runs sys (read m i k recv) s out z ↔
      Runs sys (validated (honorsRead v (o.own k)) v) t out z := by
  rw [read,through_trap path,after_ok call,after_ok (base.own k)]

theorem read_invalid
    (path : Runs sys (route m (key "get") (i+1) i) s (.ok (.trap f handler target)) u)
    (call : Runs sys (trap f handler target [keyValue k,recv]) u (.ok v) t)
    (base : Target m t.heap target o)
    (frozen : o.own k = some (.data x false e false)) (changed : v ≠ x) :
    Runs sys (read m i k recv) s (.error .typeError) t := by
  rw [read_iff path call base,frozen,honorsRead,decide_eq_false changed]
  exact .done

theorem write_iff
    (path : Runs sys (route m (key "set") (i+1) i) s (.ok (.trap f handler target)) u)
    (call : Runs sys (trap f handler target [keyValue k,v,recv]) u (.ok verdict) t)
    (yes : truth verdict = true) (base : Target m t.heap target o) :
    Runs sys (write m i k v recv strict) s out z ↔
      Runs sys (validated (honorsWrite v (o.own k)) (if strict then v else flag true)) t out z := by
  rw [write,through_trap path,after_ok call,yes]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  rw [after_ok (base.own k)]
  cases honorsWrite v (o.own k) <;> cases strict <;> rfl

theorem write_denied
    (path : Runs sys (route m (key "set") (i+1) i) s (.ok (.trap f handler target)) u)
    (call : Runs sys (trap f handler target [keyValue k,v,recv]) u (.ok verdict) t)
    (no : truth verdict = false) :
    Runs sys (write m i k v recv false) s (.ok (flag false)) t ∧
      Runs sys (write m i k v recv true) s (.error .typeError) t := by
  constructor <;> rw [write,through_trap path,after_ok call,no] <;> exact .done

theorem write_invalid
    (path : Runs sys (route m (key "set") (i+1) i) s (.ok (.trap f handler target)) u)
    (call : Runs sys (trap f handler target [keyValue k,v,recv]) u (.ok verdict) t)
    (yes : truth verdict = true) (base : Target m t.heap target o)
    (frozen : o.own k = some (.data x false e false)) (changed : v ≠ x) :
    Runs sys (write m i k v recv strict) s (.error .typeError) t := by
  rw [write_iff path call yes base,frozen,honorsWrite,decide_eq_false changed]
  exact .done

theorem snapshot_own (k : Key) (d : Option Descriptor) (b : Bool) :
    (snapshot k d b).own k = d := by
  cases d with
  | none => rfl
  | some d =>
    change (if k = k then some d else none) = _
    rw [ite_eq_left rfl]

theorem same_report (o : Object) (k : Key) (reported : Option Descriptor) :
    honorsOwn (snapshot k (o.own k) o.extensible) k reported =
      honorsOwn o k reported := by
  unfold honorsOwn
  rw [snapshot_own]
  rfl

theorem report_iff {r : Exit (Option Descriptor)}
    (base : Target m t.heap target o)
    (converted : Runs sys (Defs.toFields m (.object fields)) t (.ok d) a) :
    Runs sys (checkOwn m target k fields (o.own k)) t r z ↔
      Runs sys (validated (honorsOwn o k (some d.complete)) (some d.complete)) a r z := by
  rw [checkOwn,after_ok base.flexible,after_ok converted]
  dsimp only
  rw [same_report]

theorem same_definition (o : Object) (k : Key) (d : Fields) :
    honorsDefine (snapshot k (o.own k) o.extensible) k d = honorsDefine o k d := by
  unfold honorsDefine
  rw [snapshot_own]
  rfl

theorem define_iff {r : Exit Bool}
    (path : Runs sys (route m (key "defineProperty") (i+1) i) s (.ok (.trap f handler target)) u)
    (description : Runs sys (describe d) u (.ok x) a)
    (call : Runs sys (trap f handler target [keyValue k,x]) a (.ok verdict) t)
    (yes : truth verdict = true) (base : Target m t.heap target o) :
    Runs sys (define m i k d) s r z ↔ Runs sys (validated (honorsDefine o k d) true) t r z := by
  rw [define,through_trap path,after_ok description,after_ok call,yes]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  rw [after_ok (base.own k),after_ok base.flexible,same_definition]

end JsProof.Flow.Proxy
