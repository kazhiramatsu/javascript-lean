import ObjectPrototypeAPI
import Test262Reflexivity

/-! Every named result is compared independently by proxy-controls.mjs.
The event strings are observations of getter/trap calls and their order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.ProxyControls

abbrev Log := List String
abbrev State := Heap Log
abbrev Traps := Proxies.Hooks Log
private def mark (h : State) (s : String) : State := {h with extra := h.extra ++ [s]}
private def x := Key.string [120]
private def y := Key.string [121]
private def z := Key.string [122]
private def one := Value.primitive (.number (Values.Number.ofNat 1))
private def plus := Value.primitive (.number .posZero)
private def minus := Value.primitive (.number .negZero)
private def nan := Value.primitive (.number .nan)
private def locked (v : Value) := Descriptor.data v false true false
private def frozen (v : Value) := ({} : Object).put x (locked v)
private def prop (v : Value) := ({} : Object).put x (.fresh v)
private def boot (o : Object) : State := ⟨[o,{},{},prop one],[]⟩
private def panic : Calls Log := fun _ _ _ h => (.typeError,mark h "unexpected")
private def bool : Bool → String
  | true => "true"
  | false => "false"

private def observe {A : Type} (finish : State → A → String) : Option (Outcome Log A) → Log
  | none => ["unsupported"]
  | some (.normal v,h) => h.extra ++ [finish h v]
  | some (.typeError,h) => h.extra ++ ["TypeError"]
  | some (.throwValue _,h) => h.extra ++ ["thrown"]

private def result {A : Type} (normal : A → String) := observe (fun _ => normal)

private def live : Traps := {Proxies.inert with
  link := fun _ id => if id = 1 then .live 0 2 else .ordinary}

private def trapping : Traps := {live with
  lookup := fun h _ _ => (.normal (some 7),mark h "lookup")}

private def listed (o : Object) (keys : List Key) : Log :=
  let hooks := {trapping with keys := fun h _ _ _ => (.normal keys,mark h "keys")}
  result (fun _ => "keys returned") (Proxies.keys hooks (boot o) 1)

private def duplicate := listed {} [x,x]
private def omitted := listed (frozen one) []
private def extra := listed {extensible := false} [x]

private def hidden : Log :=
  let hooks := {trapping with own := fun h _ _ _ _ =>
    (.normal .missing,mark (h.setNode 0 {(prop one) with extensible := false}) "closed")}
  result (fun _ => "hidden") (Proxies.own hooks (boot (prop one)) 1 x)

private def conversion : Log :=
  let hooks := {trapping with
    own := fun h _ _ _ _ => (.normal (.delayed 6),mark h "report")
    complete := fun h _ => (.normal (.data one false true true),
      mark (h.setNode 0 {extensible := false}) "convert")}
  observe (fun h d =>
    match h.node 0,d with
    | some ⟨_,false,_⟩,some (.data _ false true true) => "snapshot"
    | _,_ => "wrong") (Proxies.own hooks (boot {}) 1 x)

private def deny : Traps := {trapping with write := fun h _ _ _ _ _ _ =>
  (.normal false,mark h "refuse")}

private def refused : Log :=
  result bool (Proxies.reflectSet deny panic (boot (frozen plus)) (.object 1) x one)

private def strictRefused : Log :=
  match Assign.run (Proxies.methods deny panic) (boot (frozen plus)) (.object 1) [.object 3] with
  | none => ["unsupported"]
  | some t => result (fun _ => "assigned") (some (t.result,t.heap))

private def afterSet : Log :=
  let hooks := {trapping with write := fun h _ _ _ _ _ _ =>
    (.normal true,mark (h.setNode 0 (frozen plus)) "lock")}
  result bool (Proxies.reflectSet hooks panic (boot {}) (.object 1) x minus)

private def acceptsNaN : Log :=
  let hooks := {trapping with write := fun h _ _ _ _ _ _ => (.normal true,mark h "accept")}
  result bool (Proxies.reflectSet hooks panic (boot (frozen nan)) (.object 1) x nan)

private def noGetter : Log :=
  let hooks := {trapping with read := fun h _ _ _ _ _ => (.normal one,mark h "read")}
  let object := ({} : Object).put x (.accessor none (some 6) true false)
  result (fun _ => "got") (Proxies.get hooks panic (boot object) 1 x (.object 1))

private def afterRead : Log :=
  let hooks := {trapping with read := fun h _ _ _ _ _ =>
    (.normal one,mark (h.setNode 0 (frozen plus)) "lock")}
  result (fun _ => "got") (Proxies.get hooks panic (boot {}) 1 x (.object 1))

private def forwarding : Traps := {live with
  lookup := fun h _ method => (.normal none,mark h (match method with
    | .write => "set"
    | .own => "own"
    | .define => "define"
    | _ => "unexpected"))}

private def forwarded : Log :=
  let o := ({} : Object).put x (.accessor none (some 6) true false)
  let call : Calls Log := fun _ receiver _ h =>
    (.normal .undef,mark h (if receiver = .object 1 then "proxy" else "wrong receiver"))
  result bool (Proxies.reflectSet forwarding call (boot o) (.object 1) x one)

private def forwardedDefine : Log :=
  observe (fun h success =>
    if success && h.node 0 == some (prop one) then "created" else "wrong")
    (Proxies.reflectSet forwarding panic (boot {}) (.object 1) x one)

private def revoked : Log :=
  let hooks : Traps := {live with link := fun _ id => if id = 1 then .revoked else .ordinary}
  result bool (Proxies.reflectSet hooks panic (boot {}) (.object 0) x one (some (.object 1)))

private def explicitUndefined : Log :=
  result bool (Proxies.reflectSet live panic (boot {}) (.object 0) x one (some .undef))

private def lookupThrows : Log :=
  let hooks := {live with lookup := fun h _ _ => (.throwValue one,mark h "throw")}
  result bool (Proxies.reflectSet hooks panic (boot {}) (.object 1) x one)

private def legacy : Object := ({} : Object).put Prototypes.legacyKey (.accessor none (some 5) false true)

private def onPrototype : Calls Log := fun id receiver args h =>
  match id,args with
  | 5,[p] => (Prototypes.legacySetter Proxies.inert h receiver p).getD
      (.typeError,mark h "unsupported")
  | 6,[_] => (.normal .undef,mark h (if receiver = .object 0 then "inherited" else "wrong"))
  | _,_ => (.typeError,mark h "unexpected")

private def switched : Log :=
  let parent := ({} : Object).put x (.accessor none (some 6) true true)
  let source := (({} : Object).put Prototypes.legacyKey (.fresh (.object 2))).put x (.fresh one)
  let h : State := ⟨[{prototype := some 1},legacy,parent,source],[]⟩
  match Assign.run (Assign.ordinary onPrototype) h (.object 0) [.object 3] with
  | some ⟨.normal (.object 0),after,_⟩ =>
    match after.node 0 with
    | some ⟨some 2,_,[]⟩ => after.extra ++ ["switched"]
    | _ => ["wrong prototype"]
  | _ => ["wrong completion"]

private def cycle : Log :=
  let source := ((prop one).put Prototypes.legacyKey (.fresh (.object 0))).put y (.fresh one)
  let h : State := ⟨[{prototype := some 1},legacy,source],[]⟩
  match Assign.run (Assign.ordinary onPrototype) h (.object 0) [.object 2] with
  | some ⟨.typeError,after,_⟩ =>
    if after.node 0 == some {(prop one) with prototype := some 1} then ["TypeError","prefix"] else ["wrong"]
  | _ => ["wrong completion"]

private def sameClosed : Log :=
  let h : State := ⟨[{extensible := false},{}],[]⟩
  result bool (Prototypes.reflect Proxies.inert h (.object 0) (.primitive .null)) ++
  result bool (Prototypes.reflect Proxies.inert h (.object 0) (.object 1)) ++
  result (fun _ => "ok") (Prototypes.objectSet Proxies.inert h (.object 0) (.object 1))

private def proxyPrototype : Log :=
  let hooks := {trapping with setPrototype := fun h _ _ _ _ =>
    (.normal true,mark (h.setNode 0 {extensible := false}) "closed")}
  result bool (Prototypes.reflect hooks (boot {}) (.object 1) (.object 3))

private def snapshot : Log :=
  let source := ((({} : Object).put x (.accessor (some 6) none true true)).put y (.fresh one)).put z (.fresh one)
  let h : State := ⟨[{},source],[]⟩
  let call : Calls Log := fun _ _ _ state =>
    let changed := (((source.erase y).put z (.data one true false true)).put (.string [119]) (.fresh one))
    (.normal one,mark (state.setNode 1 changed) "recheck")
  match Assign.run (Assign.ordinary call) h (.object 0) [.object 1] with
  | some ⟨.normal (.object 0),after,_⟩ =>
    if after.node 0 == some (prop one) then after.extra ++ ["x"] else ["wrong"]
  | _ => ["wrong completion"]

theorem duplicate_check : duplicate = ["lookup","keys","TypeError"] := by kernel_rfl
theorem omitted_check : omitted = ["lookup","keys","TypeError"] := by kernel_rfl
theorem extra_check : extra = ["lookup","keys","TypeError"] := by kernel_rfl
theorem hidden_check : hidden = ["lookup","closed","TypeError"] := by kernel_rfl
theorem conversion_check : conversion = ["lookup","report","convert","snapshot"] := by kernel_rfl
theorem refused_check : refused = ["lookup","refuse","false"] := by kernel_rfl
theorem strictRefused_check : strictRefused = ["lookup","refuse","TypeError"] := by kernel_rfl
theorem afterSet_check : afterSet = ["lookup","lock","TypeError"] := by kernel_rfl
theorem acceptsNaN_check : acceptsNaN = ["lookup","accept","true"] := by kernel_rfl
theorem noGetter_check : noGetter = ["lookup","read","TypeError"] := by kernel_rfl
theorem afterRead_check : afterRead = ["lookup","lock","TypeError"] := by kernel_rfl
theorem forwarded_check : forwarded = ["set","proxy","true"] := by kernel_rfl
theorem forwardedDefine_check : forwardedDefine = ["set","own","define","created"] := by kernel_rfl
theorem revoked_check : revoked = ["TypeError"] := by kernel_rfl
theorem explicitUndefined_check : explicitUndefined = ["false"] := by kernel_rfl
theorem lookupThrows_check : lookupThrows = ["throw","thrown"] := by kernel_rfl
theorem switched_check : switched = ["inherited","switched"] := by kernel_rfl
theorem cycle_check : cycle = ["TypeError","prefix"] := by kernel_rfl
theorem sameClosed_check : sameClosed = ["true","false","TypeError"] := by kernel_rfl
theorem proxyPrototype_check : proxyPrototype = ["lookup","closed","TypeError"] := by kernel_rfl
theorem snapshot_check : snapshot = ["recheck","x"] := by kernel_rfl

end JsProof.Objects.ProxyControls

#print axioms JsProof.Objects.ProxyControls.duplicate_check
#print axioms JsProof.Objects.ProxyControls.omitted_check
#print axioms JsProof.Objects.ProxyControls.extra_check
#print axioms JsProof.Objects.ProxyControls.hidden_check
#print axioms JsProof.Objects.ProxyControls.conversion_check
#print axioms JsProof.Objects.ProxyControls.refused_check
#print axioms JsProof.Objects.ProxyControls.strictRefused_check
#print axioms JsProof.Objects.ProxyControls.afterSet_check
#print axioms JsProof.Objects.ProxyControls.acceptsNaN_check
#print axioms JsProof.Objects.ProxyControls.noGetter_check
#print axioms JsProof.Objects.ProxyControls.afterRead_check
#print axioms JsProof.Objects.ProxyControls.forwarded_check
#print axioms JsProof.Objects.ProxyControls.forwardedDefine_check
#print axioms JsProof.Objects.ProxyControls.revoked_check
#print axioms JsProof.Objects.ProxyControls.explicitUndefined_check
#print axioms JsProof.Objects.ProxyControls.lookupThrows_check
#print axioms JsProof.Objects.ProxyControls.switched_check
#print axioms JsProof.Objects.ProxyControls.cycle_check
#print axioms JsProof.Objects.ProxyControls.sameClosed_check
#print axioms JsProof.Objects.ProxyControls.proxyPrototype_check
#print axioms JsProof.Objects.ProxyControls.snapshot_check
