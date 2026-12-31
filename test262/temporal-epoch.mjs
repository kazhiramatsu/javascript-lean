// Only the initial date is needed. The next date in the trace must
// follow by exactly the observed width, including across a leap month.
// Date.UTC interprets years 0 to 99 as 1900 to 1999. Era arithmetic
// requires proleptic Gregorian dates on both sides of year zero.
const midnight = (year,day=1) => new Date(0).setUTCFullYear(year,0,day)/86400000;
export function firstDay(calendar,y) {
  switch (calendar) {
    case "iso8601": case "gregory": case "japanese": return midnight(y);
    case "buddhist": return midnight(y-543);
    case "roc": return midnight(y+1911);
    case "indian": return midnight(y+78,81);
    case "coptic": return 1824665-2440588+365*y+Math.floor(y/4);
    case "ethiopic": return 1723856-2440588+365*y+Math.floor(y/4);
    case "ethioaa":
      return 1723856-2440588+365*(y-5500)+Math.floor((y-5500)/4);
    case "islamic-civil": case "islamic-tbla":
      return (calendar === "islamic-civil" ? 1948440 : 1948439)-2440588+
        354*(y-1)+Math.floor((11*y+3)/30);
    case "persian": return 1948320-2440588+365*(y-1)+Math.floor((8*y+21)/33);
    default: throw new Error("unknown calendar "+calendar);
  }
}
