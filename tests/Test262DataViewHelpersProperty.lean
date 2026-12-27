import Test262DataViewHelpers
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewHelpers.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem property_value : checked r#"var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, "empty", {}); assert(view.hasOwnProperty("empty")); Object.defineProperty(view, "item", {value:"initial",enumerable:false,writable:true,configurable:true}); verifyProperty(view,"item",{writable:true,value:"initial",configurable:true,enumerable:false,});"# = some true := by kernel_rfl

theorem property_value_wrong : checked r#"var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, "empty", {}); assert(view.hasOwnProperty("empty")); Object.defineProperty(view, "item", {value:"initial",enumerable:false,writable:true,configurable:true}); verifyProperty(view,"item",{writable:true,value:"other",configurable:true,enumerable:false,});"# = some false := by kernel_rfl

theorem property_readonly : checked r#"var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, "empty", {}); assert(view.hasOwnProperty("empty")); Object.defineProperty(view, "item", {value:"initial",enumerable:false,writable:false,configurable:true}); verifyProperty(view,"item",{writable:false,value:"initial",configurable:true,enumerable:false,});"# = some true := by kernel_rfl

theorem property_readonly_wrong : checked r#"var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, "empty", {}); assert(view.hasOwnProperty("empty")); Object.defineProperty(view, "item", {value:"initial",enumerable:false,writable:false,configurable:true}); verifyProperty(view,"item",{writable:true,value:"initial",configurable:true,enumerable:false,});"# = some false := by kernel_rfl

theorem property_own : checked r#"var buffer = new SharedArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, "empty", {}); assert(view.hasOwnProperty("empty")); Object.defineProperty(view, "item", {value:"initial",enumerable:false,writable:true,configurable:true}); verifyProperty(view,"item",{writable:true,value:"initial",configurable:true,enumerable:false,});"# = some true := by kernel_rfl

theorem property_own_wrong : checked r#"var buffer = new SharedArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, "empty", {}); assert(view.hasOwnProperty("item")); Object.defineProperty(view, "item", {value:"initial",enumerable:false,writable:true,configurable:true}); verifyProperty(view,"item",{writable:true,value:"initial",configurable:true,enumerable:false,});"# = some false := by kernel_rfl

theorem property_writable : checked r#"var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, "empty", {}); assert(view.hasOwnProperty("empty")); Object.defineProperty(view, "item", {value:"initial",enumerable:false,writable:true,configurable:true}); verifyProperty(view,"item",{writable:true,value:"initial",configurable:true,enumerable:false,});"# = some true := by kernel_rfl

theorem property_writable_wrong : checked r#"var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, "empty", {}); assert(view.hasOwnProperty("empty")); Object.defineProperty(view, "item", {value:"initial",enumerable:false,writable:true,configurable:true}); verifyProperty(view,"item",{writable:false,value:"initial",configurable:true,enumerable:false,});"# = some false := by kernel_rfl

theorem property_hidden : checked r#"var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, "empty", {}); assert(view.hasOwnProperty("empty")); Object.defineProperty(view, "item", {value:"unlikelyValue",enumerable:false,writable:true,configurable:true}); verifyProperty(view,"item",{writable:true,value:"unlikelyValue",configurable:true,enumerable:false,});"# = some true := by kernel_rfl

theorem property_hidden_wrong : checked r#"var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, "empty", {}); assert(view.hasOwnProperty("empty")); Object.defineProperty(view, "item", {value:"unlikelyValue",enumerable:false,writable:true,configurable:true}); verifyProperty(view,"item",{writable:true,value:"unlikelyValue",configurable:true,enumerable:true,});"# = some false := by kernel_rfl

theorem property_deleted : checked r#"var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, "empty", {}); assert(view.hasOwnProperty("empty")); Object.defineProperty(view, "item", {value:"unlikelyValue2",enumerable:false,writable:false,configurable:true}); verifyProperty(view,"item",{writable:false,value:"unlikelyValue2",configurable:true,enumerable:false,});"# = some true := by kernel_rfl

theorem property_deleted_wrong : checked r#"var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, "empty", {}); assert(view.hasOwnProperty("empty")); Object.defineProperty(view, "item", {value:"unlikelyValue2",enumerable:false,writable:false,configurable:true}); verifyProperty(view,"item",{writable:false,value:"unlikelyValue2",configurable:false,enumerable:false,});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewHelpers.Controls

#print axioms JsProof.Test262.DataViewHelpers.Controls.property_value
#print axioms JsProof.Test262.DataViewHelpers.Controls.property_value_wrong
#print axioms JsProof.Test262.DataViewHelpers.Controls.property_readonly
#print axioms JsProof.Test262.DataViewHelpers.Controls.property_readonly_wrong
#print axioms JsProof.Test262.DataViewHelpers.Controls.property_own
#print axioms JsProof.Test262.DataViewHelpers.Controls.property_own_wrong
#print axioms JsProof.Test262.DataViewHelpers.Controls.property_writable
#print axioms JsProof.Test262.DataViewHelpers.Controls.property_writable_wrong
#print axioms JsProof.Test262.DataViewHelpers.Controls.property_hidden
#print axioms JsProof.Test262.DataViewHelpers.Controls.property_hidden_wrong
#print axioms JsProof.Test262.DataViewHelpers.Controls.property_deleted
#print axioms JsProof.Test262.DataViewHelpers.Controls.property_deleted_wrong
