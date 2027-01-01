import FlowProxyTrap

/-! Proxy extensibility and prototype operations. Each invariant reads
the target in the post-trap world. Failure does not undo a user call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects.Prototypes (encode decode)

def onNode {α : Type} (i : Nat) (f : World → Objects.Object → Action α) : Action α :=
  .read fun s =>
    match s.heap.node i with
    | none => .blocked "missing proxy target"
    | some o => f s o

def openCheck (i : Nat) : Action Bool :=
  .read fun s =>
    if exotic s.heap i then Act.bind (.send (.intercept i .extensible)) fun v => Act.pure (truth v)
    else onNode i fun _ o => Act.pure o.extensible

def extensible (m : Module) (i : Nat) : Action Val :=
  through m i (key "isExtensible")
    (fun base => onNode base fun _ o => Act.pure (flag o.extensible)) fun f handler target =>
    Act.bind (trap f handler target []) fun v =>
    Act.bind (openCheck target) fun actual =>
      validated (truth v == actual) (flag actual)

def prevent (m : Module) (i : Nat) (strict : Bool) : Action Val :=
  through m i (key "preventExtensions")
    (fun base => onNode base fun s o =>
      if Module.opaqueFunction m s.heap base then .blocked "function extensibility"
      else .write {s with heap := s.heap.setNode base {o with extensible := false}}
        (answer strict (.object i) true)) fun f handler target =>
    Act.bind (trap f handler target []) fun v =>
      if !truth v then answer strict (.object i) false
      else Act.bind (openCheck target) fun actual =>
        if actual then Act.stop .typeError else answer strict (.object i) true

def ordinaryProto (m : Module) (i : Nat) : Action Val :=
  onNode i fun s o =>
    if i = Module.functionProto m then Act.pure (.object 0)
    else if (Module.callableIn m s.heap i).isSome &&
        ((closureAt s.heap i).bind Closure.classData).isNone then .blocked "function prototype"
    else Act.pure (encode o.prototype)

/-- A GetPrototypeOf trap can report a different object only if the
underlying target is extensible. -/
def prototype (m : Module) (i : Nat) : Action Val :=
  through m i (key "getPrototypeOf") (ordinaryProto m) fun f handler target =>
    Act.bind (trap f handler target []) fun v =>
      if (decode v).isNone then Act.stop .typeError
      else Act.bind (openCheck target) fun flexible =>
        if flexible then Act.pure v
        else Act.bind (.send (.intercept target .prototype)) fun p =>
          validated (decide (p = v)) v

def result (strict : Bool) (v : Val) (s : World) :
    Option (Objects.Outcome Slots Bool) → Action Val
  | none => .blocked "invalid ordinary internal method"
  | some (.normal ok,h) => .write {s with heap := h} (answer strict v ok)
  | some (.typeError,h) => .write {s with heap := h} (Act.stop .typeError)
  | some (.throwValue e,h) => .write {s with heap := h} (Act.stop (.throwValue e))

def setPlain (m : Module) (i : Nat) (proposed : Option Nat) (strict : Bool)
    (base : Nat) : Action Val :=
  .read fun s =>
    let cls := ((closureAt s.heap base).bind Closure.classData).isSome
    if proposed.any (exotic s.heap) then .blocked "proxy as prototype"
    else if cls && proposed == some 0 then .blocked "class inheriting directly from Object.prototype"
    else if !cls && (enabled m s.heap base || proposed.any (enabled m s.heap)) then
      .blocked "function prototype"
    else if base = Module.arrayProto m && proposed != some 0 then
      .blocked "intrinsic array prototype chain"
    else result strict (.object i) s (Objects.Prototypes.Change.update 0 s.heap base proposed)

def setPrototype (m : Module) (i : Nat) (proposed : Option Nat) (strict : Bool) : Action Val :=
  through m i (key "setPrototypeOf") (setPlain m i proposed strict) fun f handler target =>
    Act.bind (trap f handler target [encode proposed]) fun v =>
      if !truth v then answer strict (.object i) false
      else Act.bind (openCheck target) fun flexible =>
        if flexible then answer strict (.object i) true
        else Act.bind (.send (.intercept target .prototype)) fun p =>
          if p = encode proposed then answer strict (.object i) true else Act.stop .typeError

end JsProof.Flow.Proxy
