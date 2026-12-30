/* Dates and times as text and as terms. */
:- module(date, [parse_time/2, parse_time/3, day_of_the_week/2, day_of_the_year/2,
                 date_time_value/3]).
:- autoload(library(error)).
:- autoload(library(lists)).

/* The formats are tried in this order, and the first that fits counts. */
parse_time(Text, Stamp) :- parse_time(Text, _, Stamp).
parse_time(Text, Format, Stamp) :-
    ( is_list(Text) -> Codes = Text ; atom_codes(Text, Codes) ),
    time_format(Format), phrase(time(Format, Date), Codes), !,
    date_time_stamp(Date, Stamp).

time_format(iso_8601).
time_format(rfc_1123).
time_format(rfc_1036).
time_format(asctime).

/* A day by itself starts at midnight in UTC. A time without a zone is one of
 * the place where the program runs. */
time(iso_8601, Date) -->
    iso_day(Day),
    (   [C], { C == 0'T ; C == 0'\s }
    ->  { Day = Year/Month/MDay-whole },
        clock_or_hour(Hour, Minute, Second), zone_if_any(Offset),
        { Date = date(Year, Month, MDay, Hour, Minute, Second, Offset, _, _) }
    ;   { Day = Year/Month/MDay-_, Date = date(Year, Month, MDay, 0, 0, 0, 0, _, _) }
    ).
time(rfc_1123, date(Year, Month, Day, Hour, Minute, Second, Offset, _, _)) -->
    short_day, ", ", spaces,
    two(Day, 1, 31), spaces, month(Month), spaces, four(Year), spaces,
    clock(Hour, Minute, Second), spaces, named_zone_if_any(Offset).
time(rfc_1036, date(Year, Month, Day, Hour, Minute, Second, Offset, _, _)) -->
    long_day, ", ", spaces,
    two(Day, 1, 31), "-", month(Month), "-", two(Short, 0, 99), spaces,
    clock(Hour, Minute, Second), spaces, named_zone_if_any(Offset),
    { Short >= 70 -> Year is 1900+Short ; Year is 2000+Short }.
time(asctime, date(Year, Month, Day, Hour, Minute, Second, _, _, _)) -->
    short_day, " ", month(Month), " ",
    ( " " -> digit(Day), { Day > 0 } ; two(Day, 1, 31) ), " ",
    clock(Hour, Minute, Second), " ", four(Year).

/* The day of a year can be named by month, by week or by its number. Only a
 * whole day can have a time. */
iso_day(Year/Month/Day-Whole) -->
    ( "-" -> four(Y), { Year is -Y } ; four(Year) ),
    (   "-W", two(Week, 1, 53), "-", between(WeekDay, 1, 7)
    ->  { week_day(Year, Week, WeekDay, Day), Month = 1, Whole = whole }
    ;   "W", two(Week, 1, 53)
    ->  (   between(WeekDay, 1, 7) -> { Whole = whole } ; { WeekDay = 1, Whole = part }   ),
        { week_day(Year, Week, WeekDay, Day), Month = 1 }
    ;   "-", three(Day, 1, 366), \+ digit(_)
    ->  { Month = 1, Whole = whole }
    ;   "-", two(Month, 1, 12)
    ->  (   "-" -> two(Day, 1, 31), { Whole = whole } ; { Day = 1, Whole = part }   )
    ;   two(Month, 1, 12), two(Day, 1, 31), { Whole = whole }
    ).

/* The first week is the one with the 4th of January. The day is counted from
 * the 1st of that month. */
week_day(Year, Week, WeekDay, Day) :-
    day_of_the_week(date(Year, 1, 4), Fourth),
    Day is 4-Fourth+7*(Week-1)+WeekDay.

/* The colons are there or are not. Only seconds have a fraction. */
clock_or_hour(Hour, Minute, Second) -->
    two(Hour, 0, 23),
    (   ":", two(Minute, 0, 59) -> ( ":", second(Second) -> [] ; { Second = 0 } )
    ;   two(Minute, 0, 59) -> ( second(Second) -> [] ; { Second = 0 } )
    ;   { Minute = 0, Second = 0 }
    ).
clock(Hour, Minute, Second) --> two(Hour, 0, 23), ":", two(Minute, 0, 59), ":", second(Second).

second(Second) -->
    two(Whole, 0, 60),
    (   ( "." ; "," ), digits(Digits), { Digits = [_|_] }
    ->  { append([0'0,0'.|Digits], [], Codes), number_codes(Fraction, Codes), Second is Whole+Fraction }
    ;   { Second = Whole }
    ).

/* Seconds west of UTC, unbound for the zone of this place. */
zone_if_any(Offset) --> ( zone(Offset) -> [] ; [] ).
named_zone_if_any(Offset) --> ( "GMT" ; "UTC" ), !, { Offset = 0 }.
named_zone_if_any(Offset) --> zone_if_any(Offset).
zone(0) --> "Z".
zone(Offset) -->
    ( "+" -> { Sign = -1 } ; "-", { Sign = 1 } ),
    two(Hours, 0, 23),
    ( ":" -> two(Minutes, 0, 59) ; two(Minutes, 0, 59) -> [] ; { Minutes = 0 } ),
    { Offset is Sign*60*(60*Hours+Minutes) }.

short_day --> { short(Day, _) }, Day, !.
long_day --> { short(Day, Rest) }, Day, Rest, !.
short(`Mon`, `day`).
short(`Tue`, `sday`).
short(`Wed`, `nesday`).
short(`Thu`, `rsday`).
short(`Fri`, `day`).
short(`Sat`, `urday`).
short(`Sun`, `day`).

month(Month) -->
    [A,B,C],
    { nth1(Month, [`Jan`,`Feb`,`Mar`,`Apr`,`May`,`Jun`,`Jul`,`Aug`,`Sep`,`Oct`,`Nov`,`Dec`],
           [A,B,C]), ! }.

spaces --> " ", !, spaces.
spaces --> [].
digits([C|Cs]) --> digit(D), !, { C is 0'0+D }, digits(Cs).
digits([]) --> [].
digit(D) --> [C], { integer(C) -> C >= 0'0, C =< 0'9, D is C-0'0 ; code_type(C, digit(D)) }.
between(N, Low, High) --> digit(N), { N >= Low, N =< High }.
two(N, Low, High) --> digit(A), digit(B), { N is 10*A+B, N >= Low, N =< High }.
three(N, Low, High) --> digit(A), two(B, 0, 99), { N is 100*A+B, N >= Low, N =< High }.
four(N) --> two(A, 0, 99), two(B, 0, 99), { N is 100*A+B }.

/* Monday is 1, and the 1st of January is 1. */
day_of_the_week(date(Year, Month, Day), DayOfTheWeek) :-
    number(date(Year, Month, Day), '%u', DayOfTheWeek).
day_of_the_year(date(Year, Month, Day), DayOfTheYear) :-
    number(date(Year, Month, Day), '%j', DayOfTheYear).
number(Date, Format, Number) :-
    format_time(codes(Codes), Format, Date), number_codes(Number0, Codes), Number = Number0.

date_time_value(year,            date(Y,_,_,_,_,_,_,_,_), Y).
date_time_value(month,           date(_,M,_,_,_,_,_,_,_), M).
date_time_value(day,             date(_,_,D,_,_,_,_,_,_), D).
date_time_value(hour,            date(_,_,_,H,_,_,_,_,_), H).
date_time_value(minute,          date(_,_,_,_,M,_,_,_,_), M).
date_time_value(second,          date(_,_,_,_,_,S,_,_,_), S).
date_time_value(utc_offset,      date(_,_,_,_,_,_,O,_,_), O).
date_time_value(time_zone,       date(_,_,_,_,_,_,_,Z,_), Z) :- Z \== (-).
date_time_value(daylight_saving, date(_,_,_,_,_,_,_,_,D), D) :- D \== (-).
date_time_value(date,            date(Y,M,D,_,_,_,_,_,_), date(Y,M,D)).
date_time_value(time,            date(_,_,_,H,M,S,_,_,_), time(H,M,S)).
