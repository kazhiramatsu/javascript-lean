import Test262ClassPrivateShared
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateShared
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassPrivateShared.parse
#print axioms JsProof.Test262.ClassPrivateShared.Program.both
#print axioms JsProof.Test262.ClassPrivateShared.metadata_name
#print axioms JsProof.Test262.ClassPrivateShared.metadata_length
#print axioms JsProof.Test262.ClassPrivateShared.lookup_head
#print axioms JsProof.Test262.ClassPrivateShared.allocated
#print axioms JsProof.Test262.ClassPrivateShared.title_projection
#print axioms JsProof.Test262.ClassPrivateShared.build_iff
#print axioms JsProof.Test262.ClassPrivateShared.direct_iff
#print axioms JsProof.Test262.ClassPrivateShared.Direct.read
#print axioms JsProof.Test262.ClassPrivateShared.Direct.method
#print axioms JsProof.Test262.ClassPrivateShared.code_iff
#print axioms JsProof.Test262.ClassPrivateShared.via_iff
#print axioms JsProof.Test262.ClassPrivateShared.Via.get
#print axioms JsProof.Test262.ClassPrivateShared.exposed_iff
#print axioms JsProof.Test262.ClassPrivateShared.Exposed.private
#print axioms JsProof.Test262.ClassPrivateShared.immediate
#print axioms JsProof.Test262.ClassPrivateShared.ordinary_iff
#print axioms JsProof.Test262.ClassPrivateShared.transition_order
#print axioms JsProof.Test262.ClassPrivateShared.iterate_iff
#print axioms JsProof.Test262.ClassPrivateShared.construct_iff
#print axioms JsProof.Test262.ClassPrivateShared.fresh
#print axioms JsProof.Test262.ClassPrivateShared.title_iff
#print axioms JsProof.Test262.ClassPrivateShared.Titled.name
#print axioms JsProof.Test262.ClassPrivateShared.visibility_iff
#print axioms JsProof.Test262.ClassPrivateShared.select_iff
#print axioms JsProof.Test262.ClassPrivateShared.callable_iff
#print axioms JsProof.Test262.ClassPrivateShared.inspect_iff
#print axioms JsProof.Test262.ClassPrivateShared.Inspected.aliased
#print axioms JsProof.Test262.ClassPrivateShared.named_iff
#print axioms JsProof.Test262.ClassPrivateShared.second_iff
#print axioms JsProof.Test262.ClassPrivateShared.measure_iff
#print axioms JsProof.Test262.ClassPrivateShared.create_iff
#print axioms JsProof.Test262.ClassPrivateShared.compared_iff
#print axioms JsProof.Test262.ClassPrivateShared.repeated_iff
#print axioms JsProof.Test262.ClassPrivateShared.Measured.kept
#print axioms JsProof.Test262.ClassPrivateShared.Repeated.shared
#print axioms JsProof.Test262.ClassPrivateShared.paired_layer
#print axioms JsProof.Test262.ClassPrivateShared.installed_first
#print axioms JsProof.Test262.ClassPrivateShared.field_call
#print axioms JsProof.Test262.ClassPrivateShared.public_extra
#print axioms JsProof.Test262.ClassPrivateShared.initialized_pair

#print axioms JsProof.Test262.ClassPrivateShared.run_iff
#print axioms JsProof.Test262.ClassPrivateShared.check_iff
#print axioms JsProof.Test262.ClassPrivateShared.Passed.unique
#print axioms JsProof.Test262.ClassPrivateShared.pass
#print axioms JsProof.Test262.ClassPrivateShared.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def namedCase (stat flavor title start separator : String) (useClass : Bool) :=
  let setup := if useClass then "" else "let c=new C();"
  let receiver := if useClass then "C" else "c"
  start ++ "{" ++ stat ++ flavor ++ "#method(){};" ++ stat ++
    "getPrivateMethod(){return this.#method;}}" ++ separator ++ setup ++
    "assert.sameValue(" ++ receiver ++ ".getPrivateMethod().name,'" ++ title ++ "');"

theorem direct_generator : accepted (namedCase "" "*" "#method" "class C" "" false) = true := by
  kernel_rfl
theorem static_async : accepted (namedCase "static " "async " "#method" "var C=class" ";" true) =
    true := by kernel_rfl
theorem expression_async_gen : accepted (namedCase "" "async*" "#method" "var C=class" "\n" false) =
    true := by kernel_rfl
theorem no_hash : accepted (namedCase "" "*" "method" "class C" "" false) = false := by kernel_rfl
theorem async_newline : accepted (namedCase "" "async\n*" "#method" "class C" "" false) =
    false := by kernel_rfl
theorem wrong_receiver : accepted (namedCase "static " "*" "#method" "class C" "" false) =
    false := by kernel_rfl
theorem invalid_asi : accepted (namedCase "" "*" "#method" "var C=class" "" false) = false := by
  kernel_rfl

def checkText (expression wanted : String) :=
  "assert.sameValue(" ++ expression ++ "," ++ wanted ++ ");"

def propText (obj expected : String) :=
  "hasProp(" ++ obj ++ ",'#m'," ++ expected ++ ",'observe');"

def visibility (part expr : String) :=
  "var " ++ part ++ "=" ++ expr ++ "(obj,name);" ++ checkText part "expected,msg"

def helperText :=
  "function hasProp(obj,name,expected,msg){" ++
  visibility "hasOwnProperty" "Object.prototype.hasOwnProperty.call" ++
  visibility "hasProperty" "Reflect.has" ++ "}"

def context (start defs own inside outside : String) :=
  helperText ++ start ++ "{" ++ defs ++ "get ref(){return this.#m;}constructor(){" ++
  propText "this" own ++ checkText "typeof this.#m" "'function'" ++
  checkText "this.ref" "this.#m" ++ checkText "this.#m" "(() => this)().#m" ++
  inside ++ "}};var c=new C();var other=new C();" ++ propText "C.prototype" "false" ++
  propText "C" "false" ++ propText "c" "false" ++ checkText "c.ref" "other.ref" ++ outside

def regular (ref value : String) :=
  checkText (ref ++ "()") value ++ checkText (ref ++ ".name") "'#m'"

def yielded (ref done : String) :=
  "var res=" ++ ref ++ "().next();" ++ checkText "res.value" "'q'" ++
    checkText "res.done" done ++ checkText (ref ++ ".name") "'#m'"

def fieldCase (value : String) :=
  context "class C" "a=this.#m();#m(){return 17;}get bGetter(){return this.#b;}#b=this.#m();" "false"
    (checkText "this.a" "17" ++ checkText "this.#b" "17")
    (checkText "c.a" "17" ++ checkText "c.bGetter" value)

theorem same_identity : accepted (context "var C=class" "#m(){return 5;}" "false"
    (regular "this.#m" "5") (regular "c.ref" "5")) = true := by kernel_rfl
theorem suspended : accepted (context "class C" "*#m(){return 'q';}" "false"
    (yielded "this.#m" "true") (yielded "c.ref" "true")) = true := by kernel_rfl
theorem field_order : accepted (fieldCase "17") = true := by kernel_rfl
theorem wrong_second : accepted (fieldCase "18") = false := by kernel_rfl
theorem false_visible : accepted (context "class C" "#m(){return 5;}" "true"
    (regular "this.#m" "5") (regular "c.ref" "5")) = false := by kernel_rfl
theorem not_yielded : accepted (context "class C" "*#m(){return 'q';}" "false"
    (yielded "this.#m" "true") (yielded "c.ref" "false")) = false := by kernel_rfl
end JsProof.Test262.ClassPrivateShared
