import Test262CompoundPrivateErasure
import Test262Reflexivity

/-!
Synthetic source tests of both observing and discarded operation
results. Exercise the assignment and readback on the same receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundPrivate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2000000
#print axioms JsProof.Test262.CompoundPrivate.replace_erased
#print axioms JsProof.Test262.CompoundPrivate.rejection_only
#print axioms JsProof.Test262.CompoundPrivate.lexAll
#print axioms JsProof.Test262.CompoundPrivate.parse
#print axioms JsProof.Test262.CompoundPrivate.Program.make
#print axioms JsProof.Test262.CompoundPrivate.Program.evaluate
#print axioms JsProof.Test262.CompoundPrivate.Program.check
#print axioms JsProof.Test262.CompoundPrivate.make_iff
#print axioms JsProof.Test262.CompoundPrivate.read_method
#print axioms JsProof.Test262.CompoundPrivate.read_data
#print axioms JsProof.Test262.CompoundPrivate.data_written
#print axioms JsProof.Test262.CompoundPrivate.blocked_write
#print axioms JsProof.Test262.CompoundPrivate.signal_write
#print axioms JsProof.Test262.CompoundPrivate.getter_pair
#print axioms JsProof.Test262.CompoundPrivate.store_all
#print axioms JsProof.Test262.CompoundPrivate.erased_result
#print axioms JsProof.Test262.CompoundPrivate.applied
#print axioms JsProof.Test262.CompoundPrivate.read_ref
#print axioms JsProof.Test262.CompoundPrivate.executed
#print axioms JsProof.Test262.CompoundPrivate.all_results
#print axioms JsProof.Test262.CompoundPrivate.forbidden_skipped
#print axioms JsProof.Test262.CompoundPrivate.saved
#print axioms JsProof.Test262.CompoundPrivate.observed_field
#print axioms JsProof.Test262.CompoundPrivate.observed_identity
#print axioms JsProof.Test262.CompoundPrivate.capture_write
#print axioms JsProof.Test262.CompoundPrivate.run_iff
#print axioms JsProof.Test262.CompoundPrivate.Passed.short
#print axioms JsProof.Test262.CompoundPrivate.Passed.written
#print axioms JsProof.Test262.CompoundPrivate.check_iff
#print axioms JsProof.Test262.CompoundPrivate.pass

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.check
  | _ => false

def build (decl update observer : String) :=
  "class C{" ++ decl ++ "compoundAssignment(){return this.#" ++ update ++ ";}" ++
  observer ++ "}const o=new C();"

def first (s : String) := "assert.sameValue(o.compoundAssignment()," ++ s ++ ");"
def throws := "assert.throws(TypeError,()=>o.compoundAssignment());"
def sentinel := "function doNotCall(){throw new Test262Error('ran');}"
def data (op : String) := build "#field=14;" ("field" ++ op) "fieldValue(){return this.#field;}"
def flagCase (op : String) := sentinel ++ build
  "setterWasCalled=false;get #field(){return 0;}set #field(value){this.setterWasCalled=true;}"
  ("field" ++ op ++ "doNotCall()") "" ++ first "0" ++ "assert(!o.setterWasCalled);"

theorem data_assignment :
    accepted (data "-=5" ++ first "9" ++ "assert.sameValue(o.fieldValue(),9);") = true := by kernel_rfl

theorem wrong_field :
    accepted (data "-=5" ++ first "9" ++ "assert.sameValue(o.fieldValue(),14);") = false := by kernel_rfl

theorem setter_called : accepted (build
    "#setterCalledWith;get #field(){return 6;}set #field(value){this.#setterCalledWith=value;}"
    "field*=3" "setterCalledWithValue(){return this.#setterCalledWith;}" ++
      first "18" ++ "assert.sameValue(o.setterCalledWithValue(),18);") = true := by kernel_rfl

theorem getter_failure :
    accepted (build "get #field(){return 7;}" "field**=4" "" ++ throws) = true := by kernel_rfl

theorem method_failure :
    accepted (build "#privateMethod(){}" "privateMethod/=3" "" ++ throws) = true := by kernel_rfl

theorem short_method : accepted (sentinel ++ build "#privateMethod(){}"
    "privateMethod??=doNotCall()" "getPrivateMethodFunctionObject(){return this.#privateMethod;}" ++
    first "o.getPrivateMethodFunctionObject()") = true := by kernel_rfl

theorem short_flag : accepted (flagCase "&&=") = true := by kernel_rfl

theorem wrong_branch : accepted (flagCase "||=") = false := by kernel_rfl

theorem observable_approx :
    accepted (data "**=2" ++ first "196" ++ "assert.sameValue(o.fieldValue(),196);") = false := by kernel_rfl

/- Compare against independent decimal literals as well as binary tokens. -/
theorem binary_capture : accepted (build
    "#setterCalledWith;get #field(){return 0B10011;}set #field(value){this.#setterCalledWith=value;}"
    "field&=0b000110" "setterCalledWithValue(){return this.#setterCalledWith;}" ++
      first "2" ++ "assert.sameValue(o.setterCalledWithValue(),0b10);") = true := by kernel_rfl

theorem binary_shift : accepted (build "#field=0b01101;" "field>>>=0B10"
    "fieldValue(){return this.#field;}" ++ first "0b00011" ++
    "assert.sameValue(o.fieldValue(),3);") = true := by kernel_rfl

theorem binary_wrong_value : accepted (data "|=0b1" ++ first "14") = false := by kernel_rfl

theorem binary_bound :
    Compound.Scanner.prefixed 2 (bytes "11111111111111111111111111111111111111111111111111111;") =
      some ([.number 9007199254740991],[';']) := by kernel_rfl

theorem binary_too_long :
    Compound.Scanner.prefixed 2 (bytes "111111111111111111111111111111111111111111111111111111") =
      none := by kernel_rfl

theorem malformed_binary :
    ["0b","0B;","0b2","0b012","0b0x1","0b_0","0B1_","0b11identifier","0b001n","0b1$"].all
      (fun s => (Compound.Scanner.scan (s.utf8ByteSize+1) false (bytes s)).isNone) = true := by
  kernel_rfl

theorem hexadecimal_xor : accepted (build "#field=0xAbCd;" "field^=0X0f0F"
    "fieldValue(){return this.#field;}" ++ first "42178" ++
    "assert.sameValue(o.fieldValue(),0xa4C2);") = true := by kernel_rfl

theorem octal_boundary :
    Compound.Scanner.prefixed 8 (bytes "377);") = some ([.number 255],[')', ';']) := by kernel_rfl

theorem exact_maximum :
    Compound.Scanner.prefixed 16 (bytes "1fffffffffffff;") = some ([.number 9007199254740991],[';']) :=
  by kernel_rfl

theorem radix_reject :
    ["0o08","0O_3","0O8","0x","0xg","0x5$","0x1n","0x1Z","0x1_0","0x20000000000000"].all
      (fun s => (Compound.Scanner.scan (s.utf8ByteSize+1) false (bytes s)).isNone) = true := by
  kernel_rfl

end JsProof.Test262.CompoundPrivate

#print axioms JsProof.Test262.Compound.Scanner.magnitude
#print axioms JsProof.Test262.Compound.Scanner.prefixed
#print axioms JsProof.Test262.Compound.Scanner.numeric
#print axioms JsProof.Test262.CompoundPrivate.hexadecimal_xor
#print axioms JsProof.Test262.CompoundPrivate.octal_boundary
#print axioms JsProof.Test262.CompoundPrivate.exact_maximum
#print axioms JsProof.Test262.CompoundPrivate.radix_reject
