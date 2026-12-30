:- module(xsb_error_handler, [xsb_error_get_tag/2, xsb_error_get_message/2]).
xsb_error_get_tag(error(Tag, _), Tag).
xsb_error_get_message(error(_, Message), Message).
