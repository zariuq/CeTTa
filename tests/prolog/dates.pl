% Dates and times. Every law names its time zone, so that the machine's own
% does not matter.
:- use_module(laws).
:- use_module(library(date)).
:- discontiguous law/3.

:- locale_create(L, "C", []), set_locale(L).
utc(date(2024, 2, 29, 13, 5, 9.25, 0, 'UTC', -)).
east(date(2024, 2, 29, 13, 5, 9.25, -19800, -, -)).
west(date(2024, 12, 30, 0, 5, 9.0, 12600, -, -)).
shown(Format, S) :- utc(D), format_time(string(S), Format, D, posix).
shown_east(Format, S) :- east(D), format_time(string(S), Format, D, posix).
shown_west(Format, S) :- west(D), format_time(string(S), Format, D, posix).

law(stamp_date_time(0, D, 'UTC'), D, [date(1970, 1, 1, 0, 0, 0.0, 0, 'UTC', -)]).
law(stamp_date_time(0, D, 0), D, [date(1970, 1, 1, 0, 0, 0.0, 0, -, -)]).
law(stamp_date_time(0, D, -3600), D, [date(1970, 1, 1, 1, 0, 0.0, -3600, -, -)]).
law(stamp_date_time(1709211909.25, D, 'UTC'), D, [date(2024, 2, 29, 13, 5, 9.25, 0, 'UTC', -)]).
law(stamp_date_time(-1, D, 'UTC'), D, [date(1969, 12, 31, 23, 59, 59.0, 0, 'UTC', -)]).
law(stamp_date_time(-62135596800, D, 'UTC'), D, [date(1, 1, 1, 0, 0, 0.0, 0, 'UTC', -)]).
law(stamp_date_time(a, _, 'UTC'), x, raises(type_error(float, a))).
law(stamp_date_time(_, _, 'UTC'), x, raises(instantiation_error)).
law(stamp_date_time(0, _, foo), x, raises(domain_error(timezone, foo))).
law((utc(D), date_time_stamp(D, S)), S, [1709211909.25]).
law((east(D), date_time_stamp(D, S)), S, [1709192109.25]).
law(date_time_stamp(date(2024, 14, 1, 0, 0, 0, 0, -, -), S), S, [1738368000.0]).
law(date_time_stamp(date(2024, 1, 31, 25, 61, 61, 0, -, -), S), S, [1706752921.0]).
law(date_time_stamp(date(2023, 2, 29, 0, 0, 0, 0, -, -), S), S, [1677628800.0]).
law(date_time_stamp(foo, _), x, raises(type_error(time, foo))).
law(date_time_stamp(_, _), x, raises(instantiation_error)).
law((utc(D), date_time_value(date, D, V)), V, [date(2024, 2, 29)]).
law((utc(D), date_time_value(time, D, V)), V, [time(13, 5, 9.25)]).
law((utc(D), findall(K-V, date_time_value(K, D, V), L)), L,
    [[year-2024, month-2, day-29, hour-13, minute-5, second-9.25, utc_offset-0, time_zone-'UTC', date-date(2024, 2, 29), time-time(13, 5, 9.25)]]).

law(day_of_the_week(date(2024, 2, 29), D), D, [4]).
law(day_of_the_week(date(2023, 12, 31), D), D, [7]).
law(day_of_the_year(date(2024, 12, 31), D), D, [366]).
law(week_ordinal(2024, 9, 4, D), D, raises(existence_error(procedure, week_ordinal/4))).
law(date_create(date(2024, 1, 31), date(0, 1, 0), D), D, raises(existence_error(procedure, date_create/3))).

law(parse_time('2024-02-29', S), S, [1709164800.0]).
law(parse_time('2024-02-29T13:05:09Z', S), S, [1709211909.0]).
law(parse_time('2024-02-29T13:05:09.25Z', S), S, [1709211909.25]).
law(parse_time('2024-02-29T13:05:09+05:30', S), S, [1709192109.0]).
law(parse_time('2024-02-29T13:05:09-0530', S), S, [1709231709.0]).
law(parse_time('20240229T130509Z', S), S, [1709211909.0]).
law(parse_time('2024-W09-4', S), S, [1709164800.0]).
law(parse_time('2024-060', S), S, [1709164800.0]).
law(parse_time('Thu, 29 Feb 2024 13:05:09 GMT', S), S, [1709211909.0]).
law(parse_time('2024-02-29T13:05:09Z', F, S), F-S, [iso_8601-1709211909.0]).
law(parse_time('Thu, 29 Feb 2024 13:05:09 GMT', F, S), F-S, [rfc_1123-1709211909.0]).
law(parse_time('2024-02-29T13:05:09Z', rfc_1123, S), S, []).
law(parse_time("not a date", _), x, []).
law(parse_time(_, _), x, raises(instantiation_error)).

law(shown('%Y-%m-%d %H:%M:%S', S), S, ["2024-02-29 13:05:09"]).
law(shown('%a %A %b %B', S), S, ["Thu Thursday Feb February"]).
law(shown('%C %d %e %y %j %u %w', S), S, ["20 29 29 24 060 4 4"]).
% The time category is independent of the Prolog locale. In any locale
% %r expands to this format, even if the day period is empty.
law((shown('%r', S), shown('%I:%M:%S %p', T), S == T), ok, [ok]).
law(setup_call_cleanup(setlocale(time, Old, 'C'), shown('%I %l %k %p %P', S),
                       setlocale(time, _, Old)), S, ["01  1 13 PM pm"]).
law(setup_call_cleanup(setlocale(time, Old, 'C'), shown('%D|%F|%T|%R|%r', S),
                       setlocale(time, _, Old)), S, ["02/29/24|2024-02-29|13:05:09|13:05|01:05:09 PM"]).
law(shown('%+', S), S, ["Thu Feb 29 13:05:09 2024"]).
law(shown('%G %g %V %U %W', S), S, ["2024 24 09 08 09"]).
law(shown('%f %3f %6f %n%t%%', S), S, ["250000 250 250000 \n\t%"]).
law(shown('%s %z %:z %Z', S), S, ["1709211909 +0000 +00:00 UTC"]).
law(shown('%FT%T%:z', S), S, ["2024-02-29T13:05:09+00:00"]).
law(shown('%a, %d %b %Y %T GMT', S), S, ["Thu, 29 Feb 2024 13:05:09 GMT"]).
law(shown_east('%z %:z %FT%T%:z', S), S, ["+0530 +05:30 2024-02-29T13:05:09+05:30"]).
law(shown_east('%s', S), S, ["1709192109"]).
law(shown_west('%z %:z %G-W%V-%u %U %W %j', S), S, ["-0330 -03:30 2025-W01-1 52 53 365"]).
law(shown('%d %E', S), S, raises(existence_error(format, '%E'))).
law((format_time(string(S), "%Y %b", date(2024, 2, 29), posix)), S, ["2024 Feb"]).
law((utc(D), format_time(string(_), '%Y', D, foo)), x, raises(domain_error(locale, foo))).
law(format_time(string(_), '%Y', foo), x, raises(type_error(time, foo))).
law((format_time(atom(A), '%d %b %Y %T', date(1, 1, 1, 0, 0, 0, 0, 'UTC', -), posix)), A,
    ['01 Jan 1 00:00:00']).
law((format_time(atom(A), '%d %b %Y %T', date(9999, 12, 31, 23, 59, 59.999, 0, 'UTC', -), posix)), A,
    ['31 Dec 9999 23:59:59']).
% Where the text goes, and a format as any kind of text.
law((utc(D), member(To, [atom(T), string(T), codes(T), chars(T)]), format_time(To, '%y', D)), T,
    ['24', "24", [0'2, 0'4], ['2', '4']]).
law((utc(D), format_time(codes(T, R), "%y", D)), T-R, [[0'2, 0'4|X]-X]).
law((utc(D), with_output_to(string(T), format_time(current_output, [0'%, 0'y], D))), T, ["24"]).
law((utc(D), format_time(string(T), '%yé%y', D)), T, ["24é24"]).
law((utc(D), format_time(foo(_), '%y', D)), x, raises(type_error(output, foo(_)))).
law((utc(D), format_time(string(_), _, D)), x, raises(instantiation_error)).

law((collation_key(abc, A), collation_key("abc", B), A == B, collation_key(abd, C), A @< C), x, [x]).
law(collation_key(_, _), x, raises(instantiation_error)).
law(collation_key(f(x), _), x, raises(type_error(string, f(x)))).
law((setlocale(time, Old, 'C'), setlocale(time, New, Old)), New, ['C']).
law((setlocale(time, Old, Old), catch(setlocale(time, _, 'no_such_locale'), error(_, _), true),
     setlocale(time, Now, Now), Old == Now), x, [x]).
law(setlocale(foo, _, 'C'), x, raises(domain_error(category, foo))).
law(setlocale(_, _, 'C'), x, raises(instantiation_error)).

law((get_time(T), float(T), T > 1700000000), x, [x]).

:- initialization(( check_laws(dates), halt )).
