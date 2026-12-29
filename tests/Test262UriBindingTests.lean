import Test262UriBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.UriBinding.Tests

open JsProof.Values

def inspect (s : String) : Option Program := do parse (← (lex s).toOption)

example : approved true ⟨.encode,.readonly⟩ = true := by kernel_rfl
example : approved false ⟨.encode,.readonly⟩ = false := by kernel_rfl
example : approved true ⟨.decodePart,.arity⟩ = false := by kernel_rfl
example : Properties.same zero one = false := by kernel_rfl
example : inspect "if(encodeURI.propertyIsEnumerable(\"length\")!==false){throw new Test262Error(\"enum\"+(encodeURI.propertyIsEnumerable('length')));}var result=true;for(var p in encodeURI){if(p===\"length\"){result=false;}}if(result!==true){throw new Test262Error(\"key\");}" = some ⟨.encode,.lengthLoop⟩ := by kernel_rfl
example : inspect "if(decodeURIComponent.hasOwnProperty(\"length\")!==true){throw new Test262Error(\"before\"+(decodeURIComponent.hasOwnProperty(\"length\")));}delete decodeURIComponent.length;if(decodeURIComponent.hasOwnProperty(\"length\")!==false){throw new Test262Error(\"removed\"+(decodeURIComponent.hasOwnProperty(\"length\")));}if(decodeURIComponent.length===undefined){throw new Test262Error(\"inherited\");}" = some ⟨.decodePart,.deletion⟩ := by kernel_rfl
example : inspect "var x=encodeURIComponent.length;verifyNotWritable(encodeURIComponent,\"length\",null,Infinity);if(encodeURIComponent.length!==x){throw new Test262Error(\"before\"+(encodeURIComponent.length));}" = some ⟨.encodePart,.readonly⟩ := by kernel_rfl
example : inspect "if(decodeURI.length!==1){throw new Test262Error(\"arity\"+(decodeURI.length));}" = some ⟨.decode,.arity⟩ := by kernel_rfl
example : inspect "if(this.propertyIsEnumerable(\"decodeURI\")!==false){throw new Test262Error(\"enum\"+(this.propertyIsEnumerable('decodeURI')));}var result=true;for(var p in this){if(p===\"decodeURI\"){result=false;}}if(result!==true){throw new Test262Error(\"key\");}" = some ⟨.decode,.globalLoop⟩ := by kernel_rfl
example : inspect "if(encodeURI.prototype!==undefined){throw new Test262Error(\"proto\"+(encodeURI.prototype));}" = some ⟨.encode,.prototype⟩ := by kernel_rfl
example : inspect "try{new encodeURI();throw new Test262Error('ctor'+(new encodeURI()));}catch(e){if((e instanceof TypeError)!==true){throw new Test262Error(\"exception\"+(e));}}" = some ⟨.encode,.construction⟩ := by kernel_rfl
example : inspect "if(encodeURI.propertyIsEnumerable(\"length\")!==false){throw new Test262Error(\"enum\"+(encodeURI.propertyIsEnumerable('length')));}var result=true;for(var p in encodeURI){if(p===\"name\"){result=false;}}if(result!==true){throw new Test262Error(\"key\");}" = none := by kernel_rfl
example : inspect "if(decodeURIComponent.hasOwnProperty(\"length\")!==true){throw new Test262Error(\"before\"+(decodeURIComponent.hasOwnProperty(\"length\")));}delete decodeURI.length;if(decodeURIComponent.hasOwnProperty(\"length\")!==false){throw new Test262Error(\"removed\"+(decodeURIComponent.hasOwnProperty(\"length\")));}if(decodeURIComponent.length===undefined){throw new Test262Error(\"inherited\");}" = none := by kernel_rfl
example : inspect "if(decodeURIComponent.hasOwnProperty(\"length\")!==true){throw new Test262Error(\"before\"+(decodeURIComponent.hasOwnProperty(\"length\")));}delete decodeURIComponent.length;if(decodeURIComponent.hasOwnProperty(\"length\")!==false){throw new Test262Error(\"removed\"+(decodeURIComponent.hasOwnProperty(\"length\")));}if(decodeURIComponent.length!==undefined){throw new Test262Error(\"inherited\");}" = none := by kernel_rfl
example : inspect "var x=encodeURIComponent.length;verifyNotWritable(encodeURIComponent,\"length\",null,1);if(encodeURIComponent.length!==x){throw new Test262Error(\"before\"+(encodeURIComponent.length));}" = none := by kernel_rfl
example : inspect "var x=encodeURIComponent.length;verifyNotWritable(encodeURIComponent,\"length\",x,Infinity);if(encodeURIComponent.length!==x){throw new Test262Error(\"before\"+(encodeURIComponent.length));}" = none := by kernel_rfl
example : inspect "if(decodeURI.length!==2){throw new Test262Error(\"arity\"+(decodeURI.length));}" = none := by kernel_rfl
example : inspect "if(decodeURI.length!=1){throw new Test262Error(\"arity\"+(decodeURI.length));}" = none := by kernel_rfl
example : inspect "if(this.propertyIsEnumerable(\"decodeURI\")!==false){throw new Test262Error(\"enum\"+(this.propertyIsEnumerable('decodeURI')));}var result=true;for(var p in decodeURI){if(p===\"decodeURI\"){result=false;}}if(result!==true){throw new Test262Error(\"key\");}" = none := by kernel_rfl
example : inspect "if(encodeURI.prototype!==undefined){throw new Test262Error(\"proto\"+(encodeURI.prototype));}throw x;" = none := by kernel_rfl
example : inspect "if(encodeURI.prototype!==undefined){throw\nnew Test262Error(\"proto\"+(encodeURI.prototype));}" = none := by kernel_rfl
example : inspect "try{new encodeURI();throw new Test262Error('ctor'+(new encodeURI()));}catch(e){if((e instanceof URIError)!==true){throw new Test262Error(\"exception\"+(e));}}" = none := by kernel_rfl
example : inspect "try{new parseInt();throw new Test262Error('ctor'+(new encodeURI()));}catch(e){if((e instanceof TypeError)!==true){throw new Test262Error(\"exception\"+(e));}}" = none := by kernel_rfl

end JsProof.Test262.UriBinding.Tests

#print axioms JsProof.Test262.UriBinding.Native
#print axioms JsProof.Test262.UriBinding.Native.name
#print axioms JsProof.Test262.UriBinding.Native.length
#print axioms JsProof.Test262.UriBinding.Native.text
#print axioms JsProof.Test262.UriBinding.binding
#print axioms JsProof.Test262.UriBinding.initial
#print axioms JsProof.Test262.UriBinding.Signature
#print axioms JsProof.Test262.UriBinding.signature
#print axioms JsProof.Test262.UriBinding.one
#print axioms JsProof.Test262.UriBinding.zero
#print axioms JsProof.Test262.UriBinding.infinity
#print axioms JsProof.Test262.UriBinding.length
#print axioms JsProof.Test262.UriBinding.fixed
#print axioms JsProof.Test262.UriBinding.PropertiesOf
#print axioms JsProof.Test262.UriBinding.properties
#print axioms JsProof.Test262.UriBinding.stable
#print axioms JsProof.Test262.UriBinding.Form
#print axioms JsProof.Test262.UriBinding.Program
#print axioms JsProof.Test262.UriBinding.Program.helper
#print axioms JsProof.Test262.UriBinding.Checks
#print axioms JsProof.Test262.UriBinding.checked
#print axioms JsProof.Test262.UriBinding.approved
#print axioms JsProof.Test262.UriBinding.Runs
#print axioms JsProof.Test262.UriBinding.approved_iff
#print axioms JsProof.Test262.UriBinding.Read.named
#print axioms JsProof.Test262.UriBinding.Read.literal
#print axioms JsProof.Test262.UriBinding.Read.beginIf
#print axioms JsProof.Test262.UriBinding.Read.member
#print axioms JsProof.Test262.UriBinding.Read.enumeration
#print axioms JsProof.Test262.UriBinding.Read.deletion
#print axioms JsProof.Test262.UriBinding.Read.readonly
#print axioms JsProof.Test262.UriBinding.Read.property
#print axioms JsProof.Test262.UriBinding.Read.conditional
#print axioms JsProof.Test262.UriBinding.Read.caught
#print axioms JsProof.Test262.UriBinding.lex
#print axioms JsProof.Test262.UriBinding.parse
#print axioms JsProof.Test262.UriBinding.Pass
#print axioms JsProof.Test262.UriBinding.verified
#print axioms JsProof.Test262.UriBinding.Pass.replay
#print axioms JsProof.Test262.UriBinding.Pass.slot
