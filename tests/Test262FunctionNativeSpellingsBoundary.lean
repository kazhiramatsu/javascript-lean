import Test262FunctionNativeSpellings
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNativeSpellings.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionNativeSpellings.lexAll s | return false
  return (FunctionNativeSpellings.parse ts).isSome

theorem all_sites : admitted r#"/* synthetic site 0 */ assertNativeFunction ( function ( ) { } . bind ( ) ) ;
/* synthetic site 1 */ assertNativeFunction ( function fn ( ) { } . bind( ) ) ;
/* synthetic site 2 */ assertNativeFunction ( Array ) ;
/* synthetic site 3 */ assertNativeFunction ( Object . prototype . toString ) ;
/* synthetic site 4 */ assertNativeFunction ( decodeURI ) ;
/* synthetic site 5 */ assertNativeFunction ( Math . asin ) ;
/* synthetic site 6 */ assertNativeFunction ( String . prototype . blink ) ;
/* synthetic site 7 */ assertNativeFunction ( RegExp . prototype [ Symbol . split ] ) ;
/* synthetic site 8 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( RegExp.prototype,'flags' ).get ) ;
/* synthetic site 9 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( Object.prototype,'__proto__' ).get ) ;
/* synthetic site 10 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( Object.prototype,'__proto__' ).set ) ;"# = true := by kernel_rfl
theorem wrong_symbol : admitted r#"/* synthetic site 0 */ assertNativeFunction ( function ( ) { } . bind ( ) ) ;
/* synthetic site 1 */ assertNativeFunction ( function fn ( ) { } . bind( ) ) ;
/* synthetic site 2 */ assertNativeFunction ( Array ) ;
/* synthetic site 3 */ assertNativeFunction ( Object . prototype . toString ) ;
/* synthetic site 4 */ assertNativeFunction ( decodeURI ) ;
/* synthetic site 5 */ assertNativeFunction ( Math . asin ) ;
/* synthetic site 6 */ assertNativeFunction ( String . prototype . blink ) ;
/* synthetic site 7 */ assertNativeFunction ( RegExp . prototype [ Symbol . match ] ) ;
/* synthetic site 8 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( RegExp.prototype,'flags' ).get ) ;
/* synthetic site 9 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( Object.prototype,'__proto__' ).get ) ;
/* synthetic site 10 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( Object.prototype,'__proto__' ).set ) ;"# = false := by kernel_rfl
theorem getter_replaced : admitted r#"/* synthetic site 0 */ assertNativeFunction ( function ( ) { } . bind ( ) ) ;
/* synthetic site 1 */ assertNativeFunction ( function fn ( ) { } . bind( ) ) ;
/* synthetic site 2 */ assertNativeFunction ( Array ) ;
/* synthetic site 3 */ assertNativeFunction ( Object . prototype . toString ) ;
/* synthetic site 4 */ assertNativeFunction ( decodeURI ) ;
/* synthetic site 5 */ assertNativeFunction ( Math . asin ) ;
/* synthetic site 6 */ assertNativeFunction ( String . prototype . blink ) ;
/* synthetic site 7 */ assertNativeFunction ( RegExp . prototype [ Symbol . split ] ) ;
/* synthetic site 8 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( RegExp.prototype,'flags' ).set ) ;
/* synthetic site 9 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( Object.prototype,'__proto__' ).get ) ;
/* synthetic site 10 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( Object.prototype,'__proto__' ).set ) ;"# = false := by kernel_rfl
theorem extra_binding : admitted r#"/* synthetic site 0 */ assertNativeFunction ( function ( ) { } . bind ( null ) ) ;
/* synthetic site 1 */ assertNativeFunction ( function fn ( ) { } . bind( ) ) ;
/* synthetic site 2 */ assertNativeFunction ( Array ) ;
/* synthetic site 3 */ assertNativeFunction ( Object . prototype . toString ) ;
/* synthetic site 4 */ assertNativeFunction ( decodeURI ) ;
/* synthetic site 5 */ assertNativeFunction ( Math . asin ) ;
/* synthetic site 6 */ assertNativeFunction ( String . prototype . blink ) ;
/* synthetic site 7 */ assertNativeFunction ( RegExp . prototype [ Symbol . split ] ) ;
/* synthetic site 8 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( RegExp.prototype,'flags' ).get ) ;
/* synthetic site 9 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( Object.prototype,'__proto__' ).get ) ;
/* synthetic site 10 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( Object.prototype,'__proto__' ).set ) ;"# = false := by kernel_rfl
theorem shadowed : admitted r#"var assertNativeFunction = () => {};
/* synthetic site 0 */ assertNativeFunction ( function ( ) { } . bind ( ) ) ;
/* synthetic site 1 */ assertNativeFunction ( function fn ( ) { } . bind( ) ) ;
/* synthetic site 2 */ assertNativeFunction ( Array ) ;
/* synthetic site 3 */ assertNativeFunction ( Object . prototype . toString ) ;
/* synthetic site 4 */ assertNativeFunction ( decodeURI ) ;
/* synthetic site 5 */ assertNativeFunction ( Math . asin ) ;
/* synthetic site 6 */ assertNativeFunction ( String . prototype . blink ) ;
/* synthetic site 7 */ assertNativeFunction ( RegExp . prototype [ Symbol . split ] ) ;
/* synthetic site 8 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( RegExp.prototype,'flags' ).get ) ;
/* synthetic site 9 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( Object.prototype,'__proto__' ).get ) ;
/* synthetic site 10 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( Object.prototype,'__proto__' ).set ) ;"# = false := by kernel_rfl
theorem side_effect : admitted r#"/* synthetic site 0 */ assertNativeFunction ( function ( ) { } . bind ( ) ) ;
/* synthetic site 1 */ assertNativeFunction ( function fn ( ) { } . bind( ) ) ;
/* synthetic site 2 */ assertNativeFunction ( Array ) ;
/* synthetic site 3 */ assertNativeFunction ( Object . prototype . toString ) ;
/* synthetic site 4 */ assertNativeFunction ( decodeURI ) ;
/* synthetic site 5 */ assertNativeFunction ( Math . asin ) ;
/* synthetic site 6 */ assertNativeFunction ( String . prototype . blink ) ;
/* synthetic site 7 */ assertNativeFunction ( RegExp . prototype [ Symbol . split ] ) ;
/* synthetic site 8 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( RegExp.prototype,'flags' ).get ) ;
/* synthetic site 9 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( Object.prototype,'__proto__' ).get ) ;
/* synthetic site 10 */ assertNativeFunction ( Object.getOwnPropertyDescriptor( Object.prototype,'__proto__' ).set ) ;;
run();"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionNativeSpellings.Boundary.all_sites
#print axioms JsProof.Test262.FunctionNativeSpellings.Boundary.wrong_symbol
#print axioms JsProof.Test262.FunctionNativeSpellings.Boundary.getter_replaced
#print axioms JsProof.Test262.FunctionNativeSpellings.Boundary.extra_binding
#print axioms JsProof.Test262.FunctionNativeSpellings.Boundary.shadowed
#print axioms JsProof.Test262.FunctionNativeSpellings.Boundary.side_effect

end JsProof.Test262.FunctionNativeSpellings.Boundary
